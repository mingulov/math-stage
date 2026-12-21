import FormalResearch.Discrete.OffsetCompare

/-!
# Query charge model; root search and bridge crossings

Charge worst-case call sites, even if a guard skips a read. Each scalar
unit is a bounded RAM template, not one CPU instruction. A control
unit includes the fixed local arithmetic, tests and record fields at
that stage. Rank and select are worst-case, not amortized.
-/
noncomputable section
namespace FormalResearch.Discrete.Offset.Search.RAM

namespace Charge

def bit := 1
def rank := 1
def select := 1
def window := 1
def jump := 1
def control := 1
def scalar := 1

/-- Two boundary selects, read bounded substring, split fields. -/
def field := control + 2*select + window
/-- Anchored length select; unrestricted also reads a path, jumps to
the home, ranks lengths and selects the corresponding start. -/
def edge := control + select
def interval := edge + field + jump + rank + select + control
/-- At the origin, at most four source bits and one prefix rank.
Two adjacent entries, each possibly unrestricted, define the price. -/
def label := control + 4*bit
def score := control + 2*scalar
def price := label + rank + 2*interval + 2*score + control
/-- One directory address and two selects in the shallow case, then
a separate address for the local record itself. -/
def locate := control + jump + 2*select
def test := field + locate + jump + price + label + control
def bisect := control + test
def anchor := control + rank + select
def bridge := anchor + 2*test
def summary := control + 3*rank + 2*edge + interval
/-- Four calls to pick, each comparing the scores and tie fields of
two candidates. Share each evaluated score across the two comparisons. -/
def join := control + 4*(control + 2*score)
def visit := control + 2*bridge + join + summary

end Charge

/-- Pay only for the comparisons actually attempted in binary search.
The empty range and exhausted budget stop before another comparison. -/
def binary (check : ℕ → Bool) (l r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (l,Charge.control)
  | f+1 =>
    if l < r then
      let m := (l+r)/2
      let q := if check m then binary check (m+1) r f else binary check l m f
      (q.1,q.2+Charge.bisect)
    else (l,Charge.control)

theorem binary_ok (check : ℕ → Bool) (l r f : ℕ) :
    (binary check l r f).1 = Direct.binary check l r f ∧
    (binary check l r f).2 ≤ Charge.control + f*Charge.bisect := by
  induction f generalizing l r with
  | zero => simp [binary,Direct.binary]
  | succ f ih =>
    rw [binary,Direct.binary,Nat.succ_mul]
    dsimp only
    split_ifs
    · have h := ih ((l+r)/2+1) r
      exact ⟨h.1,Nat.add_le_add_right h.2 _ |>.trans (by omega)⟩
    · have h := ih l ((l+r)/2)
      exact ⟨h.1,Nat.add_le_add_right h.2 _ |>.trans (by omega)⟩
    · exact ⟨rfl,by omega⟩

open Words
variable {b : ℕ} {t : Image b} {j h a k d : ℕ} {P : ℕ → ℝ}

def initial (P : ℕ → ℝ) (t : Image b) (h : ℕ) (α : ℝ) :=
  let n := (load t 0).source.pre.data.size
  binary (test P t 0 0 h α) 0 n (n.log2+1)

theorem initial_ok (hb : 0 < b) (wide : 4*h ≤ block b)
    (ok : At t 0 h (Wire.encode P 0 h)) (α : ℝ) :
    let v := initial P t h α
    let u := Wire.encode P 0 h
    v.1 = Wire.initial P h u α ∧
    v.2 ≤ Charge.control + (u.root.source.pre.length.log2+1)*Charge.bisect := by
  rw [initial,ok.here,test_ok hb wide ok]
  exact binary_ok _ _ _ _

/-- Transfer a parent rank to one child. A failed first probe saves
the second. An out-of-range field test returns false. -/
def bridge (P : ℕ → ℝ) (t : Image b) (α : ℝ) (j z : ℕ) (s : Source)
    (k a d : ℕ) : ℕ × ℕ :=
  let p := anchor t j z s k
  if test P t k a d α p then
    (if test P t k a d α (p+1) then p+2 else p+1,Charge.anchor + 2*Charge.test)
  else (p,Charge.anchor + Charge.test)

theorem bridge_ok {u : Wire.Image} (hb : 0 < b) (wide : 4*d ≤ block b)
    (ok : At t j h u) (down : At t k d (Wire.encode P a d))
    (α : ℝ) (z : ℕ) (s : Source) :
    let r := bridge P t α j z s k a d
    r.1 = Wire.transfer P α u z s a d (Wire.encode P a d) ∧ r.2 ≤ Charge.bridge := by
  simp only [bridge,anchor_ok hb ok down,test_ok hb wide down,Wire.transfer,Charge.bridge]
  split <;> exact ⟨rfl,by dsimp only; omega⟩

end FormalResearch.Discrete.Offset.Search.RAM
