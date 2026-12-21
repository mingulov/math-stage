import FormalResearch.Discrete.OffsetEnvelope

/-!
# Exact ordered changes and logarithmic point queries

Store finite breakpoints from largest to smallest. Membership at equality
is right-active: binary search finds the first threshold ≤ α, using the
initial interval if none is active.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset

variable {P : ℕ → ℝ} {q : Stair} {α t : ℝ} {x : Segment}

abbrev Change := ℝ × Segment

def Stair.changes : Stair → List Change
  | .base _ => []
  | .step prev x t => (t,x) :: prev.changes

def Stair.initial : Stair → Segment
  | .base x => x
  | .step prev _ _ => prev.initial

def Stair.position (α : ℝ) : Stair → ℕ
  | .base _ => 0
  | .step prev _ t => if t ≤ α then 0 else prev.position α + 1

theorem Stair.change_count (q : Stair) : q.changes.length + 1 = q.height := by
  induction q with
  | base => rfl
  | step prev x t ih => rw [changes,List.length_cons,height,ih]

theorem Well.ordered (h : Well P q) :
    q.changes.Pairwise (fun a b => b.1 < a.1) ∧
      ∀ t, q.Before t → ∀ e ∈ q.changes, e.1 < t := by
  induction h with
  | base => simp [Stair.changes]
  | @step prev x h short later ih =>
    rw [Stair.changes]
    refine ⟨List.pairwise_cons.mpr ⟨ih.2 _ later,ih.1⟩,?_⟩
    intro t ht e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ht
    · exact (ih.2 _ later e he).trans ht

/-- Each recorded breakpoint is genuine: its new interval never won earlier.
This excludes zero-width records even at multiway ties. -/
theorem Well.genuine (h : Well P q) (e : Change) (he : e ∈ q.changes) :
    q.winner e.1 = e.2 ∧ ∀ α < e.1, q.winner α ≠ e.2 := by
  induction h with
  | base => simp [Stair.changes] at he
  | @step prev x h short later ih =>
    rw [Stair.changes] at he
    rcases List.mem_cons.mp he with rfl | he
    · simp only [Stair.winner,le_refl,if_true,true_and]
      intro α ha
      rw [if_neg (not_le_of_gt ha)]
      exact fun eq => (short.trans_le (h.winner_bound α).2).ne (congrArg len eq.symm)
    · have lt := h.ordered.2 _ later e he
      obtain ⟨win,old⟩ := ih he
      rw [Stair.winner,if_neg (not_le_of_gt lt)]
      refine ⟨win,?_⟩
      intro α ha
      rw [Stair.winner,if_neg (not_le_of_gt (ha.trans lt))]
      exact old α ha

theorem Stair.earlier_if_unrecorded (q : Stair) (t : ℝ)
    (miss : ¬∃ x, (t,x) ∈ q.changes) : ∃ α < t, q.winner α = q.winner t := by
  induction q with
  | base x => exact ⟨t-1,sub_lt_self _ zero_lt_one,rfl⟩
  | step prev x u ih =>
    rcases lt_trichotomy u t with lt | eq | gt
    · exact ⟨u,lt,by rw [winner,winner,if_pos le_rfl,if_pos lt.le]⟩
    · exact (miss ⟨x,by rw [← eq,changes]; exact List.mem_cons_self⟩).elim
    · obtain ⟨α,ha,win⟩ := ih (fun ⟨y,hy⟩ => miss ⟨y,List.mem_cons_of_mem _ hy⟩)
      exact ⟨α,ha,by rw [winner,winner,if_neg (not_le_of_gt (ha.trans gt)),
        if_neg (not_le_of_gt gt),win]⟩

theorem Well.exact_changes (h : Well P q) (t : ℝ) :
    (∃ x, (t,x) ∈ q.changes) ↔ ∀ α < t, q.winner α ≠ q.winner t := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨win,old⟩ := h.genuine (t,x) hx
    change q.winner t = x at win
    rw [win]
    exact old
  · intro hb
    by_contra miss
    obtain ⟨α,ha,eq⟩ := q.earlier_if_unrecorded t miss
    exact hb α ha eq

def active (α : ℝ) (e : Option Change) : Prop :=
  match e with
  | none => True
  | some (t,_) => t ≤ α

instance activeDec (α : ℝ) (e : Option Change) : Decidable (active α e) := by
  cases e with
  | none => exact isTrue trivial
  | some e => exact inferInstanceAs (Decidable (e.1 ≤ α))

theorem Stair.position_zero (h : q.Before t) (ha : t ≤ α) : q.position α = 0 := by
  cases q with
  | base => rfl
  | step prev x u =>
    have hu : u < t := h
    exact if_pos (hu.le.trans ha)

/-- All tests have exactly the threshold used by binary search. -/
theorem Well.active_iff (h : Well P q) (α : ℝ) (i : ℕ) :
    active α q.changes[i]? ↔ q.position α ≤ i := by
  induction h generalizing i with
  | base => simp [active,Stair.changes,Stair.position]
  | @step prev x h short later ih =>
    cases i with
    | zero =>
      simp only [Stair.changes,List.getElem?_cons_zero,active,Stair.position]
      split <;> simp_all
    | succ i =>
      rw [Stair.changes,List.getElem?_cons_succ,ih,Stair.position]
      split
      · next past => rw [Stair.position_zero later past]; simp
      · exact Nat.succ_le_succ_iff.symm

theorem Stair.position_spec (q : Stair) (α : ℝ) :
    q.position α ≤ q.changes.length ∧
      ((q.changes[q.position α]?).map Prod.snd).getD q.initial = q.winner α := by
  induction q with
  | base => exact ⟨le_rfl,rfl⟩
  | step prev x u ih =>
    rw [position,changes,initial,winner]
    split
    · exact ⟨Nat.zero_le _,rfl⟩
    · exact ⟨Nat.succ_le_succ ih.1,ih.2⟩

/-- Search [l,r) with sentinel r and at most fuel comparisons. -/
def bisect (v : Array Change) (α : ℝ) (l r : ℕ) : ℕ → ℕ
  | 0 => l
  | k+1 =>
    if l < r then
      let m := (l+r)/2
      if active α v[m]? then bisect v α l m k else bisect v α (m+1) r k
    else l

theorem bisect_correct {v : Array Change} {target l r fuel : ℕ}
    (cut : ∀ i, active α v[i]? ↔ target ≤ i) (lo : l ≤ target) (hi : target ≤ r)
    (bound : r-l < 2^fuel) : bisect v α l r fuel = target := by
  induction fuel generalizing l r with
  | zero =>
    rw [bisect]
    rw [Nat.pow_zero] at bound
    omega
  | succ k ih =>
    rw [bisect]
    rw [Nat.pow_succ] at bound
    split
    · simp only
      split
      · next h => exact ih lo ((cut _).mp h) (by omega)
      · next h =>
          have := mt (cut _).mpr h
          exact ih (by omega) hi (by omega)
    · omega

structure Index where
  initial : Segment
  changes : Array Change

def Stair.pack (q : Stair) : Index := ⟨q.initial,q.changes.toArray⟩

def Index.query (v : Index) (α : ℝ) : Segment :=
  let n := v.changes.size
  let i := bisect v.changes α 0 n (n.log2+1)
  (v.changes[i]?.map Prod.snd).getD v.initial

theorem Well.query_eq (h : Well P q) (α : ℝ) : q.pack.query α = q.winner α := by
  have cut : ∀ i, active α q.changes.toArray[i]? ↔ q.position α ≤ i := by
    intro i
    rw [List.getElem?_toArray]
    exact h.active_iff α i
  have hi := (q.position_spec α).1
  unfold Index.query Stair.pack
  simp only [List.size_toArray]
  rw [bisect_correct (fuel := q.changes.length.log2+1) cut (Nat.zero_le _) hi
    (by simpa using Nat.lt_log2_self (n := q.changes.length)),List.getElem?_toArray]
  exact (q.position_spec α).2

end FormalResearch.Discrete.Offset
