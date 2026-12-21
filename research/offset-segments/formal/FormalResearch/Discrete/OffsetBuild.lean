import FormalResearch.Discrete.OffsetQueues
import FormalResearch.Discrete.OffsetAssembly

/-!
# A shared construction of one cascade node

All counters in this file are ghost instrumentation (not further
computations to perform). The units are bounded RAM loops, as in
OffsetIndex.work. In particular a list passed to two consumers is built
once. We use Queues.run, not a rescan of the rows for every field.
-/
noncomputable section
namespace FormalResearch.Discrete.Offset.Search.RAM

/-- The local unrestricted solver of OffsetIndex, now with *any*
prefix accessor. Includes an allowance for three passes over a local
prefix array even if it is only a view of the global table. -/
def interior (P : ℕ → ℝ) (n : ℕ) :=
  let s := scan (indexedWeights P n) (n-1)
  let p := envelope P (lines P n)
  3*(n+1) + (density P (n-1)).steps + (density (reversed P n) (n-1)).steps +
    3*(n-1) + s.2 + s.1.length + 2*(candidates P n).length + 2*(n+1) +
    (lines P n).length + p.2 + 3*p.1.height

theorem interior_cost (P : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    interior P n ≤ 25*n := by
  obtain ⟨steps,count,_⟩ := linear_candidates P n hn
  have size := (lines_correct P n hn).2.1
  have env := (all_offsets_envelope P n hn).2.1
  unfold interior
  dsimp only
  omega

/-- Generate the decreasing lengths, run the envelope stack, and pack
the result in the same three passes as for the unrestricted solver. -/
def border (P : ℕ → ℝ) (l r : ℕ) (s : Bool) :=
  let xs := anchored l r s (r-l)
  let p := envelope P xs
  xs.length + p.2 + 3*p.1.height

theorem border_cost (P : ℕ → ℝ) {l r : ℕ} (hr : l < r) (s : Bool) :
    border P l r s ≤ 7*(r-l) := by
  have len (k : ℕ) : (anchored l r s k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [anchored,ih]
  have ne : anchored l r s (r-l) ≠ [] :=
    List.length_pos_iff.mp (by rw [len]; omega)
  have size := (envelope_correct P _ ne (anchored_sorted s le_rfl)).2.1
  rw [len] at size
  simp only [border,len]
  omega

open Local in
def records (a h : ℕ) (v : BlockIndex) : Local.Code :=
  let m := a + 2^h - a
  let xs := (entries v.opt).map (global a)
  ⟨edgeMask m v.pre, edgeMask m v.suf, bits m (xs.map len),
   xs.map (fun x => route a x h),
   crossingCode a (2^h) (xs.filter fun x => decide (through a h x))⟩

structure Stage where
  rows : List Row
  cell : Wire.Node
  ticks : ℕ

/-- A fixed number of list passes over the three local catalogs and
two child runs covers paired sampling, four two-way merges, numbering,
tags, promotion choices and local entry extraction. Charge scatter
separately. Loops over routes (including recursive descent), digits,
counter bins, slot queues, unary gaps, delimiters and packing are paid by
output bits and per-stream setup: 15 fixed streams plus 2 per path.
The final summand includes the exported rows. -/
def passes (localCount children scatter : ℕ) (c : Wire.Node) (out : ℕ) :=
  8*(localCount + children) + scatter + 8*Assembly.units c + out

def step (P : ℕ → ℝ) (a h : ℕ) (L R : List Row) : Stage :=
  let e := a+2^h
  let v := buildBlock P a e
  let xs := Origins.rows v L R
  let z := Queues.run h xs
  let keys := xs.map Row.key
  let c := Wire.store h ⟨records a h v,z.1,keys.map Key.src,mask keys⟩
  ⟨xs,c,interior (fun i => P (i+a)) (e-a) + border P a e true + border P a e false +
       passes (localSize v) (L.length + R.length) z.2 c xs.length⟩

theorem row_bound (P : ℕ → ℝ) (a h : ℕ) :
    (Origins.annotated P a h).length ≤ 6*2^h := by
  have z := (stored_budget P h a 0).1
  rwa [← Origins.projected,List.length_map] at z

theorem cell_ok (P : ℕ → ℝ) {a h : ℕ} {L R : List Row}
    (eq : (step P a h L R).rows = Origins.annotated P a h) :
    (step P a h L R).cell = Wire.store h (Packed.store P a h) := by
  simp only [step] at eq ⊢
  rw [eq,Queues.run_ok,Origins.projected]
  rfl

theorem step_cost (P : ℕ → ℝ) {a h : ℕ} {L R : List Row}
    (eq : (step P a h L R).rows = Origins.annotated P a h)
    (small : L.length + R.length ≤ 6*2^h) :
    (step P a h L R).ticks ≤ 1400*2^h := by
  have c := cell_ok P eq
  have bits := congrArg Wire.Node.bits c
  rw [Wire.node_bits] at bits
  have payload := Storage.node_bits P a h
  rw [← bits] at payload
  have dirs : (step P a h L R).cell.aux.size + 1 = 2^(h/2+1) := by
    rw [c]; exact Directory.table_size _ _ _
  rw [pow_succ] at dirs
  have smallTree : 2^(h/2) ≤ 2^h := Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0 < 2^h := Nat.pow_pos (by decide)
  have ok : a < a+2^h := by omega
  have i := interior_cost (fun j => P (j+a)) (show 0 < a+2^h-a by omega)
  have s := border_cost P ok true
  have t := border_cost P ok false
  have v := local_bound P ok
  have rows := row_bound P a h
  rw [←eq] at rows
  have paid : (Queues.run h (step P a h L R).rows).2 = (step P a h L R).rows.length := by
    rw [Queues.run_ok]
  change interior (fun j => P (j+a)) (a+2^h-a) + border P a (a+2^h) true +
    border P a (a+2^h) false + passes (localSize (buildBlock P a (a+2^h)))
    (L.length+R.length) (Queues.run h (step P a h L R).rows).2
    (step P a h L R).cell (step P a h L R).rows.length ≤ _
  rw [paid,passes,Assembly.units_eq]
  omega

end FormalResearch.Discrete.Offset.Search.RAM
