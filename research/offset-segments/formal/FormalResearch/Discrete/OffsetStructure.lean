import FormalResearch.Discrete.OffsetIndex

/-!
# Structural lemmas used by range catalogs

The following proofs concern mathematical intervals and canonical optima.
They do not certify a packed implementation or a bound on storage in bits.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset

variable {P D : ℕ → ℝ} {α β : ℝ} {n a b c d j : ℕ}

/-- On raising the threshold, any new component meeting an old one is contained
in the old one. This includes equal thresholds and tied path weights. -/
theorem Component.refines (x : Component D α n a b) (y : Component D β n c d)
    (le : α ≤ β) (meet₁ : a < d) (meet₂ : c < b) : a ≤ c ∧ d ≤ b := by
  obtain ⟨_,left,right⟩ := (component_iff x.1 x.2.1).mp x
  have inside := ((component_iff y.1 y.2.1).mp y).1
  constructor
  · by_contra! h
    exact (not_lt_of_ge ((left (by omega)).trans le)) (inside a h meet₁)
  · by_contra! h
    exact (not_lt_of_ge ((right (h.trans_le y.2.1)).trans le)) (inside b meet₂ h)

/-- Every shortest optimizer at any threshold belongs to one laminar family.
No deterministic tie-break is needed for this conclusion. -/
theorem Shortest.laminar (x : Shortest P α n a b) (y : Shortest P β n c d) :
    b ≤ c ∨ d ≤ a ∨ (a ≤ c ∧ d ≤ b) ∨ (c ≤ a ∧ b ≤ d) := by
  by_cases bc : b ≤ c
  · exact .inl bc
  by_cases da : d ≤ a
  · exact .inr (.inl da)
  have xc := shortest_is_component x
  have yc := shortest_is_component y
  rcases le_total α β with le | le
  · exact .inr (.inr (.inl (xc.refines yc le (by omega) (by omega))))
  · exact .inr (.inr (.inr (yc.refines xc le (by omega) (by omega))))

/-- Ordering distinct central-cut crossings by decreasing length orders starts
nondecreasingly. A unary first-difference encoding can therefore use unsigned gaps. -/
theorem Shortest.crossing_order (x : Shortest P α n a b) (y : Shortest P β n c d)
    (ax : a < j) (xb : j < b) (cy : c < j) (yd : j < d) (short : d-c < b-a) :
    a ≤ c ∧ d ≤ b := by
  have := x.laminar y
  omega

/-- Canonical selection among subintervals of [l,r), in global coordinates. -/
def LocalLeader (P : ℕ → ℝ) (α : ℝ) (l r : ℕ) (s : Segment) : Prop :=
  l ≤ s.1 ∧ Valid r s ∧ ∀ z, l ≤ z.1 → Valid r z → Prefer P α s z

/-- The canonical answer remains selected when restricted to a subblock that
contains it, including equal-score and equal-length competitors. -/
theorem LocalLeader.restrict {l r u v : ℕ} {s : Segment}
    (h : LocalLeader P α l r s) (lu : l ≤ u) (vr : v ≤ r)
    (left : u ≤ s.1) (right : s.2 ≤ v) : LocalLeader P α u v s := by
  refine ⟨left, ⟨h.2.1.1,right⟩, ?_⟩
  intro z hz hvalid
  exact h.2.2 z (lu.trans hz) ⟨hvalid.1,hvalid.2.trans vr⟩

end FormalResearch.Discrete.Offset
