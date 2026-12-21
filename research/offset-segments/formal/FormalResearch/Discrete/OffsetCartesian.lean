import FormalResearch.Discrete.OffsetComponents

/-!
# A single Cartesian tree covers every offset
No assumption on the edge weights is needed; in particular, minima may tie.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset

/-- Leaves represent singletons. A branch splits at the cut `j`. -/
inductive Tree where
  | leaf
  | branch (j : ℕ) (left right : Tree)

/-- Recursive minimum-cut characterization; any tie breaking is permitted. -/
inductive Cartesian (D : ℕ → ℝ) : ℕ → ℕ → Tree → Prop where
  | leaf (l : ℕ) : Cartesian D l (l+1) .leaf
  | branch {l j r : ℕ} {u v : Tree} (hl : l < j) (hr : j < r)
      (least : ∀ i, l < i → i < r → D j ≤ D i)
      (left : Cartesian D l j u) (right : Cartesian D j r v) :
      Cartesian D l r (.branch j u v)

/-- Node intervals. The recursion describes the output, not a list-copy cost model. -/
def Tree.candidates : Tree → ℕ → ℕ → List (ℕ × ℕ)
  | .leaf, l, r => [(l,r)]
  | .branch j u v, l, r => (l,r) :: (u.candidates l j ++ v.candidates j r)

variable {D : ℕ → ℝ} {α : ℝ} {n a b l j r : ℕ} {t : Tree}

theorem Cartesian.nonempty (ht : Cartesian D l r t) : l < r := by
  cases ht with
  | leaf => omega
  | branch hl hr => omega

theorem Cartesian.size (ht : Cartesian D l r t) :
    (t.candidates l r).length = 2 * (r - l) - 1 := by
  induction ht with
  | leaf => simp [Tree.candidates]
  | branch hl hr _ _ _ ih₁ ih₂ =>
    rw [Tree.candidates, List.length_cons, List.length_append, ih₁, ih₂]
    omega

theorem Cartesian.bounds (ht : Cartesian D l r t) (h : (a,b) ∈ t.candidates l r) :
    l ≤ a ∧ a < b ∧ b ≤ r := by
  induction ht with
  | leaf =>
    simp [Tree.candidates] at h
    omega
  | branch hl hr _ _ _ ih₁ ih₂ =>
    simp only [Tree.candidates, List.mem_cons, Prod.mk.injEq, List.mem_append] at h
    rcases h with h | h | h
    · omega
    · have := ih₁ h
      omega
    · have := ih₂ h
      omega


theorem Cartesian.nodup (ht : Cartesian D l r t) : (t.candidates l r).Nodup := by
  induction ht with
  | leaf => simp [Tree.candidates]
  | @branch l j r u v hl hr _ left right ih₁ ih₂ =>
    rw [Tree.candidates, List.nodup_cons, List.nodup_append]
    refine ⟨?_,ih₁,ih₂,?_⟩
    · intro h
      rcases List.mem_append.mp h with h | h
      · have := left.bounds h
        omega
      · have := right.bounds h
        omega
    · rintro ⟨a,b⟩ ha x hx rfl
      have := left.bounds ha
      have := right.bounds hx
      omega

/-- A component cannot straddle a split unless it occupies that entire node. -/
theorem Cartesian.component_mem (ht : Cartesian D l r t) (h : Component D α n a b)
    (hl : l ≤ a) (hr : b ≤ r) (hrn : r ≤ n) : (a,b) ∈ t.candidates l r := by
  have hab := h.1
  have hbn := h.2.1
  obtain ⟨internal, west, east⟩ := (component_iff hab hbn).mp h
  induction ht with
  | leaf =>
    simp [Tree.candidates]
    omega
  | @branch l j r u v hj hk least _ _ ih₁ ih₂ =>
    simp only [Tree.candidates, List.mem_cons, Prod.mk.injEq, List.mem_append]
    by_cases h₁ : b ≤ j
    · exact Or.inr (Or.inl (ih₁ hl h₁ (by omega)))
    by_cases h₂ : j ≤ a
    · exact Or.inr (Or.inr (ih₂ h₂ hr hrn))
    have hj' := internal j (by omega) (by omega)
    left
    constructor
    · by_contra hn
      exact (not_lt_of_ge (west (by omega))) (hj'.trans_le (least a (by omega) (by omega)))
    · by_contra hn
      exact (not_lt_of_ge (east (by omega))) (hj'.trans_le (least b (by omega) (by omega)))

/-! ## A measured single-pass monotone stack

The head of the stack is the deepest unfinished node on the right spine.
Each frame holds its cut and its finished left subtree. A step either pops
exactly one frame or pushes one new frame and terminates. The second projection
counts these steps, not elapsed time. The key order keeps the earlier cut on
ties. Closing the remaining spine costs one additional step per frame.
-/

abbrev Stack := List (ℕ × Tree)

/-- In `Frames D a s`, the pending right subtree begins at a; all positions
strictly to its left have already been incorporated in the stack. -/
inductive Frames (D : ℕ → ℝ) : ℕ → Stack → Prop where
  | empty : Frames D 0 []
  | step {a b : ℕ} {u : Tree} {s : Stack} (rest : Frames D b s)
      (left : Cartesian D b a u)
      (west : ∀ i, b < i → i < a → D a ≤ D i)
      (sorted : 0 < b → D b ≤ D a) : Frames D a ((a,u) :: s)

def close : Stack → Tree → Tree
  | [], v => v
  | (a,u) :: s, v => close s (.branch a u v)

/-- Close each remaining right-spine node with the subtree passed up to it. -/
theorem Frames.close_correct {s : Stack} {v : Tree} (hs : Frames D a s)
    (hv : Cartesian D a r v) (east : 0 < a → ∀ i, a < i → i < r → D a ≤ D i) :
    Cartesian D 0 r (close s v) := by
  induction hs generalizing v with
  | empty => exact hv
  | @step a b u s rest left west sorted ih =>
    have hba := left.nonempty
    have har := hv.nonempty
    have least : ∀ i, b < i → i < r → D a ≤ D i := by
      intro i hi hj
      rcases lt_trichotomy i a with h | h | h
      · exact west i hi h
      · rw [h]
      · exact east (by omega) i h hj
    rw [close]
    exact ih (.branch hba har least left hv)
      (fun hb i hi hj => (sorted hb).trans (least i hi hj))

/-- Push the new cut, popping strictly larger keys and folding them into
the new left child. The counter adds one for each pop and the final push. -/
def insert (D : ℕ → ℝ) (j : ℕ) (v : Tree) : Stack → Stack × ℕ
  | [] => ([(j,v)], 1)
  | (a,u) :: s =>
    if D a ≤ D j then ((j,v) :: (a,u) :: s, 1)
    else
      let p := insert D j (.branch a u v) s
      (p.1, p.2+1)

/-- Frame invariant and exact amortized accounting for insertion. -/
theorem Frames.insert_correct {s : Stack} {v : Tree} (hs : Frames D a s)
    (hv : Cartesian D a j v)
    (oldEast : 0 < a → ∀ i, a < i → i < j → D a ≤ D i)
    (east : ∀ i, a < i → i < j → D j ≤ D i) :
    Frames D j (insert D j v s).1 ∧
      (insert D j v s).2 + (insert D j v s).1.length = s.length + 2 := by
  induction hs generalizing v with
  | empty =>
    exact ⟨.step .empty hv east (by omega), rfl⟩
  | @step a b u s rest left west sorted ih =>
    rw [insert]
    split
    · next h =>
        refine ⟨.step (.step rest left west sorted) hv east (fun _ => h), ?_⟩
        simp only [List.length_cons]
        omega
    · next h =>
        have hja : D j ≤ D a := (lt_of_not_ge h).le
        have hba := left.nonempty
        have haj := hv.nonempty
        have least : ∀ i, b < i → i < j → D a ≤ D i := by
          intro i hi hj
          rcases lt_trichotomy i a with g | g | g
          · exact west i hi g
          · rw [g]
          · exact oldEast (by omega) i g hj
        have h' := ih (.branch hba haj least left hv)
          (fun hb i hi hj => (sorted hb).trans (least i hi hj))
          (fun i hi hj => hja.trans (least i hi hj))
        refine ⟨h'.1, ?_⟩
        simp only [List.length_cons]
        omega

/-- Incorporate the first k internal cuts. -/
def scan (D : ℕ → ℝ) : ℕ → Stack × ℕ
  | 0 => ([],0)
  | k+1 =>
    let s := scan D k
    let t := insert D (k+1) .leaf s.1
    (t.1, s.2 + t.2)

theorem scan_correct (D : ℕ → ℝ) (k : ℕ) :
    Frames D k (scan D k).1 ∧ (scan D k).2 + (scan D k).1.length = 2*k := by
  induction k with
  | zero => exact ⟨.empty, rfl⟩
  | succ k ih =>
    have step := ih.1.insert_correct (.leaf k) (by intros; omega) (by intros; omega)
    simp only [scan]
    exact ⟨step.1, by omega⟩

/-- At the end, supply the final singleton and close the unfinished nodes. -/
def build (D : ℕ → ℝ) (n : ℕ) : Tree :=
  close (scan D (n-1)).1 .leaf

theorem build_correct (D : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    Cartesian D 0 n (build D n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (scan_correct D k).1.close_correct (.leaf k) (by intros; omega)

/-- Tail-list traversal: one node visit and one list cell per candidate.
In contrast, recursively appending two child lists can take quadratic time. -/
def Tree.visit : Tree → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | .leaf, l, r, xs => (l,r) :: xs
  | .branch j u v, l, r, xs => (l,r) :: u.visit l j (v.visit j r xs)

theorem Tree.visit_eq (t : Tree) (l r : ℕ) (xs : List (ℕ × ℕ)) :
    t.visit l r xs = t.candidates l r ++ xs := by
  induction t generalizing l r xs with
  | leaf => rfl
  | branch j u v ih₁ ih₂ =>
    simp only [visit, candidates, ih₁, ih₂, List.cons_append, List.append_assoc]

/-- Simultaneous candidate theorem, with a specific monotone-stack construction.
The cost equality counts stack pushes, pops, and frame closures; traversal
then visits exactly 2n−1 nodes. It does not count generation of the weights. -/
theorem all_offsets_candidates (P : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    let D := weight P n
    let s := scan D (n-1)
    let t := build D n
    let xs := t.visit 0 n []
    Cartesian D 0 n t ∧ s.2 + s.1.length = 2*(n-1) ∧
      xs.length = 2*n-1 ∧ xs.Nodup ∧
      (∀ a b, (a,b) ∈ xs → a < b ∧ b ≤ n) ∧
      ∀ α a b, Shortest P α n a b → (a,b) ∈ xs := by
  have ht := build_correct (weight P n) n hn
  simp only [Tree.visit_eq, List.append_nil]
  refine ⟨ht,(scan_correct _ _).2,by simpa using ht.size,ht.nodup,
    fun a b h => (ht.bounds h).2, ?_⟩
  exact fun _ _ _ h => ht.component_mem (shortest_is_component h) (Nat.zero_le _) h.inside le_rfl

end FormalResearch.Discrete.Offset
