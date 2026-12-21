import FormalResearch.Discrete.OffsetRAM

/-!
# Scaling the tape-builder primitive

The normalized theorem already allows one linear pack pass per stream.
For an independent check, charge a supplied builder *again*, in its
own units, without assuming that building a node or tree is linear.
Aggregate all calls for time. For scratch, even all calls at one node
may overlap; no tape-building temporary survives that node.
-/
noncomputable section
namespace FormalResearch.Discrete.Offset.Search.RAM

open Words Assembly

def totalBill (f : List Bool → ℕ) : Wire.Image → ℕ
  | .leaf c => bill f (streams c)
  | .fork c l r => totalBill f l + totalBill f r + bill f (streams c)

def peakBill (f : List Bool → ℕ) : Wire.Image → ℕ
  | .leaf c => bill f (streams c)
  | .fork c l r => max (peakBill f l) (max (peakBill f r) (bill f (streams c)))

theorem stage_reserve (P : ℕ → ℝ) (a h : ℕ) (l r : List Row) :
    units (step P a h l r).cell ≤ (step P a h l r).ticks := by
  simp only [step,passes]
  omega

variable {b k : ℕ}

theorem bills (p : Builder b k) (P : ℕ → ℝ) (a h : ℕ) :
    let q := execute P a h
    totalBill p.work q.data ≤ k*q.work ∧ peakBill p.scratch q.data ≤ k*q.peak := by
  induction h generalizing a with
  | zero =>
    have bound := Nat.mul_le_mul_left k (stage_reserve P a 0 [] [])
    obtain ⟨_,u,v⟩ := covered p (step P a 0 [] []).cell
    simp only [execute,totalBill,peakBill,Nat.mul_add,Nat.mul_one]
    omega
  | succ h ih =>
    obtain ⟨lw,lp⟩ := ih a
    obtain ⟨rw',rp⟩ := ih (a+2^h)
    let L := execute P a h
    let R := execute P (a+2^h) h
    let z := step P a (h+1) L.rows R.rows
    have bound : k * units z.cell ≤ k*z.ticks :=
      Nat.mul_le_mul_left k (stage_reserve _ _ _ _ _)
    obtain ⟨_,u,v⟩ := covered p z.cell
    let peak := 1+max L.peak (max (L.rows.length+R.peak)
                         (L.rows.length+R.rows.length+z.ticks))
    have l := Nat.mul_le_mul_left k (show L.peak ≤ peak by unfold peak; omega)
    have r := Nat.mul_le_mul_left k (show R.peak ≤ peak by unfold peak; omega)
    have c := Nat.mul_le_mul_left k (show z.ticks ≤ peak by unfold peak; omega)
    change totalBill p.work L.data + totalBill p.work R.data + bill p.work (streams z.cell) ≤
      k*(1+L.work+R.work+z.ticks) ∧ max (peakBill p.scratch L.data)
      (max (peakBill p.scratch R.data) (bill p.scratch (streams z.cell))) ≤ k*peak
    constructor
    · simp only [Nat.mul_add,Nat.mul_one]
      have left : totalBill p.work L.data ≤ k*L.work := lw
      have right : totalBill p.work R.data ≤ k*R.work := rw'
      omega
    · exact max_le (lp.trans l) (max_le (rp.trans r) (v.trans (bound.trans c)))

/-- The subroutine contract is per tape, not per node or per input.
The peak includes *both* the resident image and build workspace. The
additional bills refer to the mathematical output for accounting only:
the algorithm writes directly to the single arena via fill. -/
theorem range_with_builder (x : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (p : Builder (scale (Wire.height n)) k) :
    let v := construct x n
    let u := Wire.encode (table x n) 0 (Wire.height n)
    v.work + totalBill p.work u ≤ (1+k)*(5632*(n*(n.log2+1))) ∧
    v.index.retained ≤ 3776*n ∧
    v.peak + peakBill p.scratch u ≤ (1+k)*(6624*n) ∧
    ∀ (l r : ℕ) (α : ℝ), l < r → r ≤ n →
      let q := v.index.query l r α
      Wire.Correct x α l r q.1 ∧ q.2 ≤ 1431*(n.log2+1) := by
  let h := Wire.height n
  let P := table x n
  obtain ⟨work,space,peak,query⟩ := range_index x n hn
  obtain ⟨u,v⟩ := bills p P 0 h
  obtain ⟨_,eq,w,s⟩ := execute_ok P 0 h
  rw [eq] at u v
  obtain ⟨lo,hi,height⟩ := Wire.encloses n hn
  change 2^h < 2*n at hi
  change h ≤ n.log2+1 at height
  have limit : (h+1)*2^h ≤ 4*(n*(n.log2+1)) := by
    have a := Nat.mul_le_mul (show h+1 ≤ 2*(n.log2+1) by omega) hi.le
    rw [Nat.mul_mul_mul_comm,Nat.mul_comm (n.log2+1) n] at a
    exact a
  have t := u.trans (Nat.mul_le_mul_left k (show (execute P 0 h).work ≤
    5632*(n*(n.log2+1)) by omega))
  have s' := v.trans (Nat.mul_le_mul_left k (show (execute P 0 h).peak ≤ 6624*n by omega))
  dsimp only
  rw [Nat.add_mul 1 k,Nat.add_mul 1 k,Nat.one_mul,Nat.one_mul]
  exact ⟨Nat.add_le_add work t,space,Nat.add_le_add peak s',query⟩

end FormalResearch.Discrete.Offset.Search.RAM
