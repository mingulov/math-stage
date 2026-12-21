import FormalResearch.Discrete.OffsetCartesian

/-!
# Two linear density scans compute the actual cut weights

Each scan maintains a stack of predecessor indices. The top edge certifies
the maximum mean at its right endpoint. Popping joins two adjacent intervals:
the new edge supports all intervening points, with equality allowed.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset

variable {P : ℕ → ℝ} {a b i j k n : ℕ} {α β : ℝ}

theorem score_nonpos_iff (P : ℕ → ℝ) (α : ℝ) (h : a < b) :
    score P α a b ≤ 0 ↔ mean P a b ≤ α := by
  exact not_lt.symm.trans ((not_congr (mean_gt_iff P α h).symm).trans not_lt)

theorem score_nonneg_iff (P : ℕ → ℝ) (α : ℝ) (h : a < b) :
    0 ≤ score P α a b ↔ α ≤ mean P a b := by
  have hp : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt h)
  exact sub_nonneg.trans (le_div_iff₀ hp).symm

theorem score_zero (P : ℕ → ℝ) (h : a < b) :
    score P (mean P a b) a b = 0 :=
  le_antisymm ((score_nonpos_iff _ _ h).mpr le_rfl) ((score_nonneg_iff _ _ h).mpr le_rfl)

theorem score_antitone (P : ℕ → ℝ) (a b : ℕ) (h : α ≤ β) :
    score P β a b ≤ score P α a b :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) _

/-- A chord bounds the slopes from every intermediate vertex to its end. -/
def Supports (P : ℕ → ℝ) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → mean P i b ≤ mean P a b

/-- The incoming edge ending at b has the best slope over *all* earlier vertices. -/
def Best (P : ℕ → ℝ) (a b : ℕ) : Prop :=
  ∀ i, i < b → mean P i b ≤ mean P a b

theorem Best.eq_leftMean (h : Best P a b) (hab : a < b) :
    mean P a b = leftMean P b := by
  apply le_antisymm
  · apply le_of_not_gt
    intro he
    have := (peak_gt_iff (fun i => mean P i b) (leftMean P b) (b-1)).mpr ⟨a, by omega, he⟩
    exact (lt_irrefl (leftMean P b)) this
  · apply le_of_not_gt
    intro he
    obtain ⟨i,hi,hi'⟩ := (peak_gt_iff (fun i => mean P i b) (mean P a b) (b-1)).mp he
    exact (not_lt_of_ge (h i (by omega))) hi'

/-- The joined slope lies between the slopes of the two consecutive pieces. -/
theorem between (hab : a < b) (hbj : b < j) (h : mean P b j ≤ mean P a b) :
    mean P b j ≤ mean P a j ∧ mean P a j ≤ mean P a b := by
  constructor
  · apply (score_nonneg_iff _ _ (hab.trans hbj)).mp
    rw [score_split P _ hab.le hbj.le, score_zero P hbj, add_zero]
    exact (score_nonneg_iff _ _ hab).mpr h
  · apply (score_nonpos_iff _ _ (hab.trans hbj)).mp
    rw [score_split P _ hab.le hbj.le, score_zero P hab, zero_add]
    exact (score_nonpos_iff _ _ hbj).mpr h

/-- If the top edge is too steep, it is safe to remove its right endpoint. -/
theorem pop_safe (hab : a < b) (hbj : b < j) (left : Best P a b)
    (right : Supports P b j) (h : mean P b j ≤ mean P a b) :
    Supports P a j := by
  intro i hai hij
  obtain ⟨lo,hi⟩ := between hab hbj h
  by_cases hib : i < b
  · have h₁ := (score_nonpos_iff P _ hib).mpr (left i hib)
    have h₂ := score_zero P hab
    rw [score_split P _ hai hib.le] at h₂
    have h₃ : 0 ≤ score P (mean P a b) a i :=
      h₂.ge.trans (add_le_of_nonpos_right h₁)
    have h₄ := h₃.trans (score_antitone P a i hi)
    have h₅ := score_zero P (hab.trans hbj)
    rw [score_split P _ hai hij.le] at h₅
    exact (score_nonpos_iff P _ hij).mp ((le_add_of_nonneg_left h₄).trans h₅.le)
  · exact (right i (by omega) hij).trans lo

/-- Once the predecessor edge is no steeper, the resulting slope is global. -/
theorem stop_safe (hbj : b < j) (left : Best P a b)
    (right : Supports P b j) (h : mean P a b ≤ mean P b j) : Best P b j := by
  intro i hij
  by_cases hib : i < b
  · apply (score_nonpos_iff _ _ hij).mp
    rw [score_split P _ hib.le hbj.le, score_zero P hbj, add_zero]
    exact (score_nonpos_iff _ _ hib).mpr ((left i hib).trans h)
  · exact right i (by omega) hij

/-- Stack of prefix indices preceding the current endpoint. Each stored chord
has a global support certificate; no numerical convexity oracle is assumed. -/
inductive Hull (P : ℕ → ℝ) : ℕ → List ℕ → Prop where
  | start : Hull P 0 []
  | step {a b : ℕ} {s : List ℕ} (prev : Hull P a s) (h : a < b) (best : Best P a b) :
      Hull P b (a::s)

structure Update where
  stack : List ℕ
  value : ℝ
  steps : ℕ

/-- Count one step per pop and one for the terminating push. -/
def extend (P : ℕ → ℝ) (j b : ℕ) : List ℕ → Update
  | [] => ⟨[b],mean P b j,1⟩
  | a::s =>
    if mean P a b < mean P b j then ⟨b::a::s,mean P b j,1⟩
    else
      let u := extend P j a s
      {u with steps := u.steps + 1}

theorem Hull.extend_correct {s : List ℕ} (hs : Hull P b s) (hbj : b < j)
    (right : Supports P b j) :
    let u := extend P j b s
    Hull P j u.stack ∧ u.value = leftMean P j ∧ u.steps + u.stack.length = s.length + 2 := by
  induction hs with
  | start =>
    have h : Best P 0 j := fun i hi => right i (Nat.zero_le _) hi
    exact ⟨.step .start hbj h,h.eq_leftMean hbj,rfl⟩
  | @step a b s prev hab best ih =>
    simp only [extend]
    split
    · next h =>
        have hb := stop_safe hbj best right h.le
        refine ⟨.step (.step prev hab best) hbj hb,hb.eq_leftMean hbj,?_⟩
        simp only [List.length_cons]
        omega
    · next h =>
        have rec' := ih (hab.trans hbj) (pop_safe hab hbj best right (le_of_not_gt h))
        refine ⟨rec'.1,rec'.2.1,?_⟩
        simp only [List.length_cons]
        omega

structure Density where
  stack : List ℕ
  values : List ℝ
  steps : ℕ

/-- All left densities, listed in reverse chronological order. -/
def density (P : ℕ → ℝ) : ℕ → Density
  | 0 => ⟨[],[],0⟩
  | k+1 =>
    let d := density P k
    let u := extend P (k+1) k d.stack
    ⟨u.stack,u.value::d.values,d.steps+u.steps⟩

/-- Exact peak means at every prefix, with an amortized stack identity. -/
theorem density_correct (P : ℕ → ℝ) (n : ℕ) :
    let d := density P n
    Hull P n d.stack ∧ d.steps + d.stack.length = 2*n ∧ d.values.length = n ∧
      ∀ i (hi : i < d.values.length), d.values[i] = leftMean P (n-i) := by
  induction n with
  | zero =>
    simp only [density]
    exact ⟨.start,rfl,rfl,fun _ hi => by simp at hi⟩
  | succ k ih =>
    have h := ih.1.extend_correct (j := k+1) (by omega) (by
      intro i hi hj
      rw [show i = k by omega])
    simp only [density]
    refine ⟨h.1,by omega,by rw [List.length_cons,ih.2.2.1],?_⟩
    rintro (_|i) hi
    · exact h.2.1
    · rw [List.getElem_cons_succ, Nat.succ_sub_succ_eq_sub]
      exact ih.2.2.2 i _

/-- Prefix sums of the reversed array, up to an irrelevant additive constant. -/
def reversed (P : ℕ → ℝ) (n i : ℕ) := -P (n-i)

theorem reversed_mean (P : ℕ → ℝ) (hab : a < b) (hbn : b ≤ n) :
    mean (reversed P n) a b = mean P (n-b) (n-a) := by
  unfold mean reversed
  rw [neg_sub_neg, show n-a-(n-b) = b-a by omega]

theorem reversed_left (P : ℕ → ℝ) (hj : j < n) :
    leftMean (reversed P n) (n-j) = rightMean P n j := by
  unfold leftMean rightMean
  apply le_antisymm
  · apply le_of_not_gt
    intro he
    obtain ⟨i,hi,gt⟩ := (peak_gt_iff _ _ _).mp he
    rw [reversed_mean P (by omega : i < n-j) (by omega), show n-(n-j) = j by omega] at gt
    apply (lt_irrefl (peak (fun k => mean P j (j+1+k)) (n-(j+1))))
    apply (peak_gt_iff _ _ _).mpr
    refine ⟨n-i-(j+1),by omega,?_⟩
    rw [show j+1+(n-i-(j+1)) = n-i by omega]
    exact gt
  · apply le_of_not_gt
    intro he
    obtain ⟨i,hi,gt⟩ := (peak_gt_iff _ _ _).mp he
    apply (lt_irrefl (peak (fun k => mean (reversed P n) k (n-j)) (n-j-1)))
    apply (peak_gt_iff _ _ _).mpr
    refine ⟨n-(j+1+i),by omega,?_⟩
    rw [reversed_mean P (by omega : n-(j+1+i) < n-j) (by omega),
      show n-(n-j) = j by omega, show n-(n-(j+1+i)) = j+1+i by omega]
    exact gt

/-- Compute exactly n-1 thresholds. Index j−1 holds cut j. -/
def cutArray (P : ℕ → ℝ) (n : ℕ) : Array ℝ :=
  let forward := density P (n-1)
  let backward := density (reversed P n) (n-1)
  (List.zipWith min forward.values.reverse backward.values).toArray

/-- Two scans, one reversal, and a pointwise minimum. -/
theorem cutArray_correct (P : ℕ → ℝ) (n : ℕ) :
    (cutArray P n).size = n-1 ∧
      (density P (n-1)).steps + (density (reversed P n) (n-1)).steps ≤ 4*(n-1) ∧
      ∀ j, 0 < j → j < n → (cutArray P n).getD (j-1) 0 = weight P n j := by
  have f := density_correct P (n-1)
  have g := density_correct (reversed P n) (n-1)
  have hsize : (cutArray P n).size = n-1 := by
    simp only [cutArray,List.size_toArray,List.length_zipWith,List.length_reverse,
      f.2.2.1,g.2.2.1,min_self]
  refine ⟨hsize,by omega,?_⟩
  intro j hj hn
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some, cutArray]
  rw [List.getElem_toArray, List.getElem_zipWith, List.getElem_reverse,
      f.2.2.2, g.2.2.2, f.2.2.1]
  rw [show n-1-(n-1-1-(j-1)) = j by omega,
      show n-1-(j-1) = n-j by omega, reversed_left P hn]
  rfl

/-- Cartesian validity depends only on the internal weights. -/
theorem Cartesian.congr {D E : ℕ → ℝ} {t : Tree} (h : Cartesian D a b t)
    (same : ∀ i, a < i → i < b → D i = E i) : Cartesian E a b t := by
  induction h with
  | leaf => exact .leaf _
  | @branch l j r u v hl hr least _ _ ih₁ ih₂ =>
    refine .branch hl hr ?_ (ih₁ fun i hi hk => same i hi (by omega))
      (ih₂ fun i hi hk => same i (by omega) hk)
    intro i hi hk
    rw [← same j hl hr, ← same i hi hk]
    exact least i hi hk

/-- Only one indexed lookup per request, including the irrelevant endpoints. -/
def indexedWeights (P : ℕ → ℝ) (n : ℕ) : ℕ → ℝ :=
  let tab := cutArray P n
  fun j => tab.getD (j-1) 0

def candidates (P : ℕ → ℝ) (n : ℕ) :=
  (build (indexedWeights P n) n).visit 0 n []

/-- A concrete simultaneous candidate list with both density passes included.
The step bound counts all pushes, pops and final Cartesian stack closures.
The output traversal visits 2n−1 nodes. -/
theorem linear_candidates (P : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    let s := scan (indexedWeights P n) (n-1)
    let xs := candidates P n
    (density P (n-1)).steps + (density (reversed P n) (n-1)).steps +
      s.2 + s.1.length ≤ 6*(n-1) ∧
      xs.length = 2*n-1 ∧ xs.Nodup ∧
      (∀ a b, (a,b) ∈ xs → a < b ∧ b ≤ n) ∧
      ∀ α a b, Shortest P α n a b → (a,b) ∈ xs := by
  have hc := cutArray_correct P n
  have hs := scan_correct (indexedWeights P n) (n-1)
  have ht := (build_correct (indexedWeights P n) n hn).congr (E := weight P n) hc.2.2
  simp only [candidates, Tree.visit_eq, List.append_nil]
  refine ⟨by omega,by simpa using ht.size,ht.nodup,fun a b h => (ht.bounds h).2,?_⟩
  exact fun _ _ _ h => ht.component_mem (shortest_is_component h) (Nat.zero_le _) h.inside le_rfl

end FormalResearch.Discrete.Offset
