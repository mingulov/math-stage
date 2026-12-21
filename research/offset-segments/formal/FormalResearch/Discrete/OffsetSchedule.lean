import FormalResearch.Discrete.OffsetBuild

/-!
# Postorder evaluation with explicit lifetimes

The output arena holds *packed* streams as soon as a cell is finished.
The Image component names their logical contents, not a simultaneous
unpacked copy. The two other data buffers returned by recursive calls
are the temporary augmented catalogs, not stored keys.
-/
noncomputable section
namespace FormalResearch.Discrete.Offset.Search.RAM

structure Run where
  data : Wire.Image
  rows : List Row
  work : ℕ
  peak : ℕ

/-- One frame is live across both recursive calls. While building the
right subtree only the *root rows* of the left one must survive. While
combining we keep both child runs. A node can allocate and keep one
bounded record per charged tick, even if it recycles nothing internally.
This includes the exported rows, scratch space for the raw payload and
per-stream construction scratch. No such scratch survives a return. -/
def execute (P : ℕ → ℝ) (a : ℕ) : ℕ → Run
  | 0 =>
    let z := step P a 0 [] []
    ⟨.leaf z.cell,z.rows,1+z.ticks,1+z.ticks⟩
  | h+1 =>
    let l := execute P a h
    let r := execute P (a+2^h) h
    let z := step P a (h+1) l.rows r.rows
    ⟨.fork z.cell l.data r.data,z.rows,
     1+l.work+r.work+z.ticks,
     1+max l.peak (max (l.rows.length+r.peak)
                         (l.rows.length+r.rows.length+z.ticks))⟩

theorem execute_ok (P : ℕ → ℝ) (a h : ℕ) :
    let q := execute P a h
    q.rows = Origins.annotated P a h ∧ q.data = Wire.encode P a h ∧
    q.work ≤ 1401*((h+1)*2^h) ∧ q.peak ≤ 1407*2^h := by
  induction h generalizing a with
  | zero =>
    have eq : (step P a 0 [] []).rows = Origins.annotated P a 0 := rfl
    have budget := step_cost P eq (by decide)
    simp only [execute,Wire.encode,cell_ok P eq,pow_zero] at *
    exact ⟨eq,trivial,by omega,by omega⟩
  | succ h ih =>
    obtain ⟨lr,ld,lw,lp⟩ := ih a
    obtain ⟨rr,rd,rw',rp⟩ := ih (a+2^h)
    let L := (execute P a h).rows
    let R := (execute P (a+2^h) h).rows
    have x : L.length ≤ 6*2^h := by rw [show L = _ from lr]; apply row_bound
    have y : R.length ≤ 6*2^h := by rw [show R = _ from rr]; apply row_bound
    have eq : (step P a (h+1) L R).rows = Origins.annotated P a (h+1) := by
      rw [show L = _ from lr,show R = _ from rr]
      rfl
    have budget := step_cost P eq (by rw [pow_succ]; omega)
    have pos : 0 < 2^h := Nat.pow_pos (by decide)
    simp only [execute,Wire.encode]
    refine ⟨eq,?_,?_,?_⟩
    · rw [cell_ok P eq,ld,rd]
    · have split : (h+1+1)*2^(h+1) = (h+1)*2^h*2 + 2^(h+1) := by
        rw [Nat.add_mul,Nat.one_mul,pow_succ,Nat.mul_assoc]
      rw [split,pow_succ]
      rw [pow_succ] at budget
      unfold L R at budget
      omega
    · rw [pow_succ]
      rw [pow_succ] at budget
      unfold L R at budget
      unfold L at x
      unfold R at y
      omega

end FormalResearch.Discrete.Offset.Search.RAM
