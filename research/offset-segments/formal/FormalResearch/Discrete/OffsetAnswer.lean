import FormalResearch.Discrete.OffsetProbe

/-!
# From bit-vector probes to an answer including its adjusted score

One root search, one transfer to every visited child, and three local
interval reads per covered node. Search flags and ranks operate on actual
bit lists. This verifies the control flow and the mathematical accesses,
not the runtime of Lean's list or tree operations.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Wire

def left : Image → Image
  | .leaf t => .leaf t
  | .fork _ L _ => L

def right : Image → Image
  | .leaf t => .leaf t
  | .fork _ _ R => R

def visit (P : ℕ → ℝ) (α : ℝ) (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Image → Summary × ℕ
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

private theorem direct_left (P : ℕ → ℝ) (b h : ℕ) :
    Direct.left (Packed.encode P b (h+1)) = Packed.encode P b h := rfl

private theorem direct_right (P : ℕ → ℝ) (b h : ℕ) :
    Direct.right (Packed.encode P b (h+1)) = Packed.encode P (b+2^h) h := rfl

theorem visit_eq (P : ℕ → ℝ) (α : ℝ) (b h l r z : ℕ) :
    visit P α b h l r z (encode P b h) =
      Direct.visit P α b h l r z (Packed.encode P b h) := by
  induction h generalizing b l r z with
  | zero => rw [visit,Direct.visit,summary_eq]
  | succ h ih =>
    rw [visit,Direct.visit]
    simp only [left_child,right_child,direct_left,direct_right,transfer_eq,summary_eq,ih]

def search (P : ℕ → ℝ) (h : ℕ) (t : Image) (l r : ℕ) (α : ℝ) :=
  visit P α 0 h l r (initial P h t α) t

theorem search_eq (P : ℕ → ℝ) (h l r : ℕ) (α : ℝ) :
    search P h (encode P 0 h) l r α = Direct.lookup P h (Packed.encode P 0 h) l r α := by
  rw [search,visit_eq,initial_eq]
  rfl

structure Report where
  score : ℝ
  witness : Segment
  visits : ℕ

def answer (P : ℕ → ℝ) (h : ℕ) (t : Image) (l r : ℕ) (α : ℝ) : Report :=
  let z := search P h t l r α
  ⟨value P α z.1.opt,z.1.opt,z.2⟩

def Correct (x : ℕ → ℝ) (α : ℝ) (l r : ℕ) (a : Report) :=
  let s := a.witness
  l ≤ s.1 ∧ Valid r s ∧ a.score = adjusted x α s.1 (len s) ∧
    ∀ z, l ≤ z.1 → Valid r z →
      let v := adjusted x α z.1 (len z)
      v ≤ a.score ∧ (v = a.score → len s ≤ len z) ∧
        (v = a.score → len s = len z → s.1 ≤ z.1)

theorem answer_ok (x : ℕ → ℝ) (α : ℝ) {n h l r : ℕ}
    (size : n ≤ 2^h) (proper : l < r) (inside : r ≤ n) :
    let P := table x n
    let t := encode P 0 h
    let a := answer P h t l r α
    t.root.source.pre.length.log2 + 1 ≤ h+3 ∧
    a.visits ≤ 4*h+1 ∧ Correct x α l r a := by
  obtain ⟨_,fuel,visits,lo,good,correct⟩ := Direct.direct_answer x α size proper inside
  have eq := value_adjusted x α (n:=n) (s:=(Direct.lookup (table x n) h
    (Packed.encode (table x n) 0 h) l r α).1.opt) ⟨good.1,good.2.trans inside⟩
  dsimp only [answer,Correct]
  rw [root_size,search_eq,eq]
  exact ⟨fuel,visits,lo,good,rfl,correct⟩

end FormalResearch.Discrete.Offset.Search.Wire
