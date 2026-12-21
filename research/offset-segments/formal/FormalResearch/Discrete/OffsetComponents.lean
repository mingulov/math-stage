import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

/-!
# Shortest optimal segments are threshold components

Indices are prefix lengths. A segment `[a,b)` therefore corresponds to the
inclusive positions `[a+1,b]`; its adjacent cuts are numbered `a`
and `b`. Taking an arbitrary prefix-sum function `P` covers every real input:
use `P 0 = 0` and `P (i+1) = P i + x i`. No property of `P` is assumed.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset

/-- Uniformly adjusted sum of the segment. -/
def score (P : ℕ → ℝ) (α : ℝ) (a b : ℕ) : ℝ :=
  P b - P a - α * ((b - a : ℕ) : ℝ)

/-- No nonempty competitor in the input scores more, or ties with smaller length. -/
structure Shortest (P : ℕ → ℝ) (α : ℝ) (n a b : ℕ) : Prop where
  nonempty : a < b
  inside : b ≤ n
  optimal : ∀ i j, i < j → j ≤ n → score P α i j ≤ score P α a b
  shortest : ∀ i j, i < j → j ≤ n → score P α i j = score P α a b → b - a ≤ j - i

def mean (P : ℕ → ℝ) (a b : ℕ) : ℝ := (P b - P a) / ((b - a : ℕ) : ℝ)

/-- Maximum of the values at indices 0 through k, inclusive. -/
def peak (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | k+1 => max (peak f k) (f (k+1))

def leftMean (P : ℕ → ℝ) (j : ℕ) := peak (fun i => mean P i j) (j-1)

def rightMean (P : ℕ → ℝ) (n j : ℕ) :=
  peak (fun i => mean P j (j+1+i)) (n-(j+1))

/-- The value at j matters only at actual cuts, 0 < j < n. -/
def weight (P : ℕ → ℝ) (n j : ℕ) := min (leftMean P j) (rightMean P n j)

/-- Two in-bounds vertices of a path are connected iff every intervening cut
has an edge. Cut j is the one between vertices j-1 and j. -/
def linked (D : ℕ → ℝ) (α : ℝ) (x y : ℕ) : Prop :=
  ∀ j, min x y < j → j ≤ max x y → α < D j

/-- Equality of the interval with the entire path component of its first vertex. -/
def Component (D : ℕ → ℝ) (α : ℝ) (n a b : ℕ) : Prop :=
  a < b ∧ b ≤ n ∧ ∀ x, x < n → (a ≤ x ∧ x < b ↔ linked D α a x)

theorem score_split (P : ℕ → ℝ) (α : ℝ) {a j b : ℕ} (h : a ≤ j) (k : j ≤ b) :
    score P α a b = score P α a j + score P α j b := by
  have hlen : b - a = (j - a) + (b - j) := by omega
  unfold score
  rw [hlen, Nat.cast_add, mul_add, sub_add_sub_comm, add_comm (P j - P a),
    sub_add_sub_cancel]

theorem mean_gt_iff (P : ℕ → ℝ) (α : ℝ) {a b : ℕ} (h : a < b) :
    α < mean P a b ↔ 0 < score P α a b := by
  have hp : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt h)
  exact (lt_div_iff₀ hp).trans sub_pos.symm

theorem peak_gt_iff (f : ℕ → ℝ) (α : ℝ) (k : ℕ) :
    α < peak f k ↔ ∃ i ≤ k, α < f i := by
  induction k with
  | zero => simp [peak]
  | succ k ih =>
    rw [peak, lt_max_iff, ih]
    constructor
    · rintro (⟨i, hi, he⟩ | he)
      · exact ⟨i, by omega, he⟩
      · exact ⟨k+1, le_rfl, he⟩
    · rintro ⟨i, hi, he⟩
      by_cases h : i = k+1
      · exact Or.inr (h ▸ he)
      · exact Or.inl ⟨i, by omega, he⟩

/-- The numeric threshold test equals the existence of two profitable halves.
This also fixes the comparisons at ties: an exactly-zero half is insufficient. -/
theorem weight_gt_iff (P : ℕ → ℝ) (α : ℝ) {n j : ℕ} (hj : 0 < j) (hn : j < n) :
    α < weight P n j ↔
      (∃ i, i < j ∧ 0 < score P α i j) ∧ (∃ k, j < k ∧ k ≤ n ∧ 0 < score P α j k) := by
  unfold weight leftMean rightMean
  rw [lt_min_iff, peak_gt_iff, peak_gt_iff]
  apply and_congr
  · constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i, by omega, (mean_gt_iff P α (by omega : i < j)).mp h⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨i, by omega, (mean_gt_iff P α hi).mpr h⟩
  · constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨j+1+i, by omega, by omega, (mean_gt_iff P α (by omega : j < j+1+i)).mp h⟩
    · rintro ⟨k, hk, hkn, h⟩
      refine ⟨k - (j+1), by omega, ?_⟩
      rw [show j + 1 + (k-(j+1)) = k by omega]
      exact (mean_gt_iff P α hk).mpr h

/-- Local boundary certificate iff equality with the complete connected component. -/
theorem component_iff {D : ℕ → ℝ} {α : ℝ} {n a b : ℕ} (hab : a < b) (hbn : b ≤ n) :
    Component D α n a b ↔
      (∀ j, a < j → j < b → α < D j) ∧ (0 < a → D a ≤ α) ∧ (b < n → D b ≤ α) := by
  constructor
  · rintro ⟨_, _, h⟩
    refine ⟨fun j hj hj' => (h j (by omega)).mp ⟨hj.le, hj'⟩ j (by omega) (by omega),
      fun ha => le_of_not_gt fun hD => ?_, fun hb => le_of_not_gt fun hD => ?_⟩
    · have h' := (h (a-1) (by omega)).mpr (by
        intro j hj hk
        rw [show j = a by omega]
        exact hD)
      omega
    · have h' := (h b hb).mpr (by
        intro j hj hk
        by_cases he : j = b
        · exact he.symm ▸ hD
        · exact (h j (by omega)).mp ⟨by omega, by omega⟩ j (by omega) (by omega))
      omega
  · rintro ⟨hi, hl, hr⟩
    refine ⟨hab, hbn, fun x hx => ⟨?_, ?_⟩⟩
    · rintro ⟨hx₁, hx₂⟩ j hj hk
      exact hi j (by omega) (by omega)
    · intro h
      constructor
      · by_contra ht
        exact (not_lt_of_ge (hl (by omega))) (h a (by omega) (by omega))
      · by_contra ht
        exact (not_lt_of_ge (hr (by omega))) (h b (by omega) (by omega))

/-- The cut certificate. This is necessity, not its converse.
Quantification over all shortest optima allows any tie among equal lengths. -/
theorem shortest_is_component {P : ℕ → ℝ} {α : ℝ} {n a b : ℕ}
    (h : Shortest P α n a b) : Component (weight P n) α n a b := by
  have hab := h.nonempty
  have hbn := h.inside
  apply (component_iff hab hbn).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro j hj hk
    have split := score_split P α hj.le hk.le
    apply (weight_gt_iff P α (by omega) (by omega)).mpr
    refine ⟨⟨a, hj, ?_⟩, ⟨b, hk, hbn, ?_⟩⟩
    · apply lt_of_not_ge
      intro hle
      have he : score P α j b = score P α a b :=
        le_antisymm (h.optimal j b hk hbn) (split.le.trans (add_le_of_nonpos_left hle))
      have := h.shortest j b hk hbn he
      omega
    · apply lt_of_not_ge
      intro hle
      have he : score P α a j = score P α a b :=
        le_antisymm (h.optimal a j hj (by omega)) (split.le.trans (add_le_of_nonpos_right hle))
      have := h.shortest a j hj (by omega) he
      omega
  · intro ha
    apply le_of_not_gt
    intro he
    obtain ⟨⟨i, hi, hi'⟩, _⟩ := (weight_gt_iff P α ha (by omega : a < n)).mp he
    have bound := h.optimal i b (by omega) hbn
    rw [score_split P α hi.le hab.le] at bound
    exact (not_lt_of_ge bound) (lt_add_of_pos_left _ hi')
  · intro hb
    apply le_of_not_gt
    intro he
    obtain ⟨_, ⟨k, hk, hkn, hk'⟩⟩ := (weight_gt_iff P α (by omega : 0 < b) hb).mp he
    have bound := h.optimal a k (by omega) hkn
    rw [score_split P α hab.le hk.le] at bound
    exact (not_lt_of_ge bound) (lt_add_of_pos_right _ hk')

end FormalResearch.Discrete.Offset
