import FormalResearch.Discrete.OffsetStructure
import Mathlib.Tactic.Linarith

/-!
# The first reduction in the candidate-tree construction

Use the existing range predicate, including its tie rules. These statements
only concern an optimal interval inside the supplied window. They make no
assumption about the candidate tree or its construction cost.
-/

namespace FormalResearch.Discrete.Offset

variable {P : ℕ → ℝ} {α : ℝ} {l r a b j : ℕ}

/-- An interior cut in a canonical winner leaves two strictly positive parts.
Removing a zero part would preserve the score and shorten the winner. -/
theorem LocalLeader.peel_split (h : LocalLeader P α l r (a,b))
    (aj : a < j) (jb : j < b) :
    0 < score P α a j ∧ 0 < score P α j b := by
  have la : l ≤ a := h.1
  have br : b ≤ r := h.2.1.2
  have left : Prefer P α (a,b) (a,j) := h.2.2 (a,j) la ⟨aj, jb.le.trans br⟩
  have right : Prefer P α (a,b) (j,b) := h.2.2 (j,b) (la.trans aj.le) ⟨jb, br⟩
  have ltL : score P α a j < score P α a b := by
    refine lt_of_le_of_ne left.ge ?_
    intro eq
    have le : b - a ≤ j - a := left.short eq
    omega
  have ltR : score P α j b < score P α a b := by
    refine lt_of_le_of_ne right.ge ?_
    intro eq
    have le : b - a ≤ b - j := right.short eq
    omega
  have split := score_split P α aj.le jb.le
  constructor <;> linarith only [split, ltL, ltR]

/-- In particular, even a zero optimum must be a singleton. -/
theorem LocalLeader.nonpositive_singleton (h : LocalLeader P α l r (a,b))
    (nonpos : score P α a b ≤ 0) : b = a + 1 := by
  have ab : a < b := h.2.1.1
  by_contra ne
  have mid : a + 1 < b := by omega
  obtain ⟨left, right⟩ := h.peel_split (Nat.lt_succ_self a) mid
  have split := score_split P α (Nat.le_succ a) mid.le
  linarith only [split, left, right, nonpos]

end FormalResearch.Discrete.Offset
