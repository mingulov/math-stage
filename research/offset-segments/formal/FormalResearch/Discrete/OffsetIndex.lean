import FormalResearch.Discrete.OffsetQuery

/-!
# End-to-end index from raw real input

The model is unit-cost exact-real arithmetic and indexed array access. The
work bound counts loop steps as documented on `work`; it is not a bound
on kernel reduction, bit complexity, or Lean VM wall time.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset

/-- Literal sum of the adjusted values at a through a+k−1. -/
def adjusted (x : ℕ → ℝ) (α : ℝ) (a : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => adjusted x α a k + (x (a+k)-α)

/-- Mathematical prefix recursion, used only in the proof. -/
def total (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => total x k + x k

def prefixes (x : ℕ → ℝ) : ℕ → List ℝ
  | 0 => [0]
  | k+1 =>
    let p := prefixes x k
    (p.headD 0 + x k) :: p

def table (x : ℕ → ℝ) (n : ℕ) : ℕ → ℝ :=
  let tab := (prefixes x n).reverse.toArray
  fun i => tab.getD (min i n) 0

theorem prefixes_correct (x : ℕ → ℝ) (n : ℕ) :
    (prefixes x n).length = n+1 ∧ (prefixes x n).headD 0 = total x n ∧
      ∀ i (hi : i < (prefixes x n).length), (prefixes x n)[i] = total x (n-i) := by
  induction n with
  | zero =>
    refine ⟨rfl,rfl,?_⟩
    intro i hi
    have : i = 0 := by simp [prefixes] at hi; omega
    subst i
    rfl
  | succ k ih =>
    simp only [prefixes,List.length_cons,List.headD_cons,ih.1,ih.2.1]
    refine ⟨trivial,rfl,?_⟩
    rintro (_|i) hi
    · rfl
    · rw [List.getElem_cons_succ,Nat.succ_sub_succ_eq_sub]
      exact ih.2.2 i _

theorem table_correct (x : ℕ → ℝ) {n i : ℕ} (hi : i ≤ n) : table x n i = total x i := by
  obtain ⟨size,_,get⟩ := prefixes_correct x n
  unfold table
  rw [min_eq_left hi]
  simp only [Array.getD_eq_getD_getElem?,List.getElem?_toArray]
  have hv : i < (prefixes x n).reverse.length := by rw [List.length_reverse,size]; omega
  rw [List.getElem?_eq_getElem hv,Option.getD_some,List.getElem_reverse,get,size]
  rw [show n-(n+1-1-i) = i by omega]

/-- The extension is exactly padding the input by zero-valued entries. -/
theorem table_padding (x : ℕ → ℝ) {n i : ℕ} (hi : n ≤ i) :
    table x n i = total x n := by
  rw [← table_correct x (le_refl n)]
  unfold table
  rw [min_eq_right hi,min_self]

theorem total_adjusted (x : ℕ → ℝ) (α : ℝ) (a k : ℕ) :
    score (total x) α a (a+k) = adjusted x α a k := by
  induction k with
  | zero => simp [score,adjusted]
  | succ k ih =>
    rw [adjusted,← ih,show a+(k+1) = a+k+1 by omega,
      score_split (total x) α (j := a+k) (by omega) (by omega)]
    congr 1
    simp [score,total]

theorem value_adjusted (x : ℕ → ℝ) (α : ℝ) {n : ℕ} {s : Segment} (h : Valid n s) :
    value (table x n) α s = adjusted x α s.1 (len s) := by
  obtain ⟨ha,hb⟩ := h
  rw [← total_adjusted]
  unfold value score len
  rw [table_correct x (ha.le.trans hb),table_correct x hb,Nat.add_sub_of_le ha.le]

/-- Concrete requirement referring only to the actual input entries. -/
def Answer (x : ℕ → ℝ) (α : ℝ) (n : ℕ) (s : Segment) : Prop :=
  Valid n s ∧ ∀ z, Valid n z →
    let a := adjusted x α s.1 (len s)
    let b := adjusted x α z.1 (len z)
    b ≤ a ∧ (b = a → len s ≤ len z) ∧ (b = a → len s = len z → s.1 ≤ z.1)

theorem Leader.answer {x : ℕ → ℝ} {α : ℝ} {n : ℕ} {s : Segment}
    (h : Leader (table x n) α n s) : Answer x α n s := by
  refine ⟨h.1,?_⟩
  intro z hz
  simp only [← value_adjusted x α h.1,← value_adjusted x α hz]
  exact ⟨(h.2 z hz).ge,(h.2 z hz).short,(h.2 z hz).first⟩

/-- Preprocess from the raw entries: no supplied candidate collection,
density values, Cartesian tree, breakpoints, or optimality certificate. -/
def preprocess (x : ℕ → ℝ) (n : ℕ) : Index :=
  let P := table x n
  (envelope P (lines P n)).1.pack

/-- Abstract real-RAM work meter for the algorithm above (not run to answer
a query). One iteration of any named pass costs a bounded number of exact-real
and index operations. Arrays are built once and bucket updates use one owner.

* prefix traversal, reversal, and packing: 3(n+1) slots;
* density pushes/pops; reversal, zip and packing: another 3(n−1) slots;
* Cartesian pushes, pops, and closure of its pending frames;
* one visit and one indexed bucket update per node; allocate and scan n+1 slots;
* one pass over retained lengths and envelope pushes/pops;
* three passes bounded by final height for initial line, changes, and packing.
-/
def work (x : ℕ → ℝ) (n : ℕ) : ℕ :=
  let P := table x n
  let s := scan (indexedWeights P n) (n-1)
  let p := envelope P (lines P n)
  3*(n+1) + (density P (n-1)).steps + (density (reversed P n) (n-1)).steps +
    3*(n-1) + s.2 + s.1.length + 2*(candidates P n).length + 2*(n+1) +
    (lines P n).length + p.2 + 3*p.1.height

theorem work_linear (x : ℕ → ℝ) (n : ℕ) (hn : 0 < n) : work x n ≤ 25*n := by
  let P := table x n
  obtain ⟨steps,count,_⟩ := linear_candidates P n hn
  have size := (lines_correct P n hn).2.1
  have env := (all_offsets_envelope P n hn).2.1
  unfold work
  dsimp only
  unfold P at *
  omega

/-- Popping cannot increase height; insertion adds at most one entry. -/
theorem addLine_height (P : ℕ → ℝ) (x : Segment) (q : Stair) :
    (addLine P x q).1.height ≤ q.height + 1 := by
  induction q with
  | base y => exact le_rfl
  | step prev y t ih =>
    rw [addLine]
    split
    · exact ih.trans (Nat.le_succ _)
    · exact le_rfl

theorem finish_height (P : ℕ → ℝ) (q : Stair) (xs : List Segment) :
    (finish P q xs).1.height ≤ q.height + xs.length := by
  induction xs generalizing q with
  | nil => exact le_rfl
  | cons x xs ih =>
    have step := addLine_height P x q
    have tail := ih (addLine P x q).1
    simp only [finish, List.length_cons]
    omega

/-- The output itself has at most n entries, not just 2n−1 candidates. -/
theorem envelope_size (P : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    (envelope P (lines P n)).1.height ≤ n := by
  obtain ⟨hne,size,_⟩ := lines_correct P n hn
  cases h : lines P n with
  | nil => contradiction
  | cons x xs =>
    rw [h, List.length_cons] at size
    have bound := finish_height P (.base x) xs
    simp only [Stair.height] at bound
    rw [envelope]
    omega

theorem query_budget {m n : ℕ} (h : m < n) : m.log2 + 1 ≤ n.log2 + 1 := by
  by_cases hm : m = 0
  · simp [hm]
  apply (Nat.log2_lt hm).mpr
  exact h.trans (Nat.lt_log2_self (n := n))

/-- The complete all-offset index theorem. The finite changes are in strictly
descending order. Each records the first offset at which its interval wins,
and the query evaluates by binary search with the given fuel bound. -/
theorem all_offsets_index (x : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    let v := preprocess x n
    work x n ≤ 25*n ∧ v.changes.size + 1 ≤ n ∧
    v.changes.size.log2 + 1 ≤ n.log2 + 1 ∧
    v.changes.toList.Pairwise (fun a b => b.1 < a.1) ∧
    (∀ e ∈ v.changes.toList, v.query e.1 = e.2 ∧ ∀ α < e.1, v.query α ≠ e.2) ∧
    (∀ t, (∃ s, (t,s) ∈ v.changes.toList) ↔ ∀ α < t, v.query α ≠ v.query t) ∧
    ∀ α, Answer x α n (v.query α) := by
  let P := table x n
  let q := (envelope P (lines P n)).1
  have spec := all_offsets_envelope P n hn
  have h : Well P q := spec.1
  have size : q.pack.changes.size+1 ≤ n := by
    simp only [Stair.pack,List.size_toArray,Stair.change_count]
    exact envelope_size P n hn
  have arr : q.pack.changes.toList = q.changes := by simp [Stair.pack]
  have hv : preprocess x n = q.pack := rfl
  simp only [hv,arr,h.query_eq]
  exact ⟨work_linear x n hn,size,query_budget (by omega),h.ordered.1,h.genuine,
    h.exact_changes,fun α => (spec.2.2 α).answer⟩

end FormalResearch.Discrete.Offset
