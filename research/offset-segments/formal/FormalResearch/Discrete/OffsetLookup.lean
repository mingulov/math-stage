import FormalResearch.Discrete.OffsetDirect

/-!
# Range answers by direct lookup in the logical bit representation

Neither the compressed tree nor an expanded list of keys is rebuilt at
query time. Length, rank, select, field and path accesses are mathematical
interfaces on finite data. Their constant-time implementation and memory
layout belong to the separate word-RAM argument.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Direct

open Packed

def left : Compressed → Compressed
  | .leaf t => .leaf t
  | .fork _ L _ => L

def right : Compressed → Compressed
  | .leaf t => .leaf t
  | .fork _ _ R => R

def visit (P : ℕ → ℝ) (α : ℝ) (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Compressed → Summary × ℕ
  | 0, _, _, z, t => (summary b 0 t z,1)
  | h+1, l, r, z, t =>
    if l = b ∧ r = b + 2^(h+1) then (summary b (h+1) t z,1) else
    let m := b + 2^h
    if r ≤ m then
      let x := visit P α b h l r (transfer P α t z .left b h (left t)) (left t)
      (x.1,x.2+1)
    else if m ≤ l then
      let y := visit P α m h l r (transfer P α t z .right m h (right t)) (right t)
      (y.1,y.2+1)
    else
      let x := visit P α b h l m (transfer P α t z .left b h (left t)) (left t)
      let y := visit P α m h m r (transfer P α t z .right m h (right t)) (right t)
      (combine P α l r x.1 y.1,x.2+y.2+1)

private theorem left_child (P : ℕ → ℝ) (b h : ℕ) :
    left (encode P b (h+1)) = encode P b h := rfl

private theorem right_child (P : ℕ → ℝ) (b h : ℕ) :
    right (encode P b (h+1)) = encode P (b+2^h) h := rfl

private theorem fork_walk (P : ℕ → ℝ) (α : ℝ) (b h l r z : ℕ) :
    walk P α b (h+1) l r z (build P b (h+1)) =
    let c := (build P b (h+1)).root
    if l = b ∧ r = b + 2^(h+1) then (resolve c b z,1) else
    let m := b + 2^h
    let L := build P b h
    let R := build P m h
    if r ≤ m then
      let x := walk P α b h l r (down α c z .left L) L
      (x.1,x.2+1)
    else if m ≤ l then
      let y := walk P α m h l r (down α c z .right R) R
      (y.1,y.2+1)
    else
      let x := walk P α b h l m (down α c z .left L) L
      let y := walk P α m h m r (down α c z .right R) R
      (combine P α l r x.1 y.1,x.2+y.2+1) := by
  simp only [build,Tree.root,walk,Nat.add_sub_cancel]

theorem visit_correct (P : ℕ → ℝ) (α : ℝ) (b h l r z : ℕ) :
    visit P α b h l r z (encode P b h) = walk P α b h l r z (build P b h) := by
  induction h generalizing b l r z with
  | zero =>
    rw [visit,summary_correct]
    rfl
  | succ h ih =>
    rw [visit,fork_walk]
    simp only [left_child,right_child,summary_correct,transfer_correct,ih]

def lookup (P : ℕ → ℝ) (h : ℕ) (t : Compressed) (l r : ℕ) (α : ℝ) :=
  visit P α 0 h l r (initial P h t α) t

theorem lookup_correct (P : ℕ → ℝ) (h l r : ℕ) (α : ℝ) :
    lookup P h (encode P 0 h) l r α = query P (build P 0 h) h l r α := by
  rw [lookup,visit_correct,initial_correct]
  rfl

/-- Only three side conditions on the input. All finite prices are decoded
from the prefix table and compressed records at their positions of use. -/
theorem direct_answer (x : ℕ → ℝ) (α : ℝ) {n h l r : ℕ}
    (size : n ≤ 2^h) (proper : l < r) (inside : r ≤ n) :
    let P := table x n
    let t := encode P 0 h
    let a := lookup P h t l r α
    let s := a.1.opt
    t.root.tags.length ≤ 6*2^h ∧ t.root.tags.length.log2+1 ≤ h+3 ∧ a.2 ≤ 4*h+1 ∧
    l ≤ s.1 ∧ Valid r s ∧ ∀ z, l ≤ z.1 → Valid r z →
      let u := adjusted x α s.1 (len s)
      let v := adjusted x α z.1 (len z)
      v ≤ u ∧ (v = u → len s ≤ len z) ∧ (v = u → len s = len z → s.1 ≤ z.1) := by
  dsimp only
  rw [lookup_correct,tags_length]
  exact accelerated_answer x α size proper inside

end FormalResearch.Discrete.Offset.Search.Direct
