import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace FormalResearch.Discrete

/-- A local lemma of the shortest maximum-segment cut argument, not the full algorithm. -/
theorem positive_left_of_shortest_split (left right : ℝ)
    (leftLen rightLen : ℕ) (hleft : 0 < leftLen)
    (hbetter : right ≤ left + right)
    (htie : right = left + right → leftLen + rightLen ≤ rightLen) :
    0 < left := by
  by_contra! h
  have heq : right = left + right := by linarith
  have hlen := htie heq
  omega

end FormalResearch.Discrete
