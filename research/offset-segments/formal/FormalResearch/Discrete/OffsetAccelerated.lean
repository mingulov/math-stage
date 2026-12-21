import FormalResearch.Discrete.OffsetStorage

/-!
# End-to-end accelerated range lookup over explicit lists

One root search. At each visited child, rank in the parent and select in
the child's promotion mask, then at most two key probes. At a covered node,
three ranks determine its canonical summary. The theorem below starts from
raw entries, a containing power of two, endpoints and an arbitrary real price.

These are extensional lists: this development does not assert constant-time
list indexing, prove a native work bound or replace the paper's packed decoder.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search

variable {xs ys : List Key} {b l r h : ℕ}

def resolve (c : Cell) (b z : ℕ) : Summary :=
  let v := c.localIndex
  let t := read v.opt (rank .opt c.list z)
  ⟨read v.pre (rank .pre c.list z),read v.suf (rank .suf c.list z),
    (t.1+b,t.2+b)⟩

theorem resolve_correct (P : ℕ → ℝ) (α : ℝ) (proper : b < r)
    (x : Mono xs) (y : Mono ys) :
    let c := makeCell P b r xs ys
    (resolve c b (hits α c.list)).Correct P α b r := by
  have good := sound_block P proper
  have merged := mono_augment good x y
  dsimp only [resolve,makeCell]
  rw [rank_augment .opt α merged,rank_augment .pre α merged,rank_augment .suf α merged]
  dsimp only
  rw [read_hits _ good.1, read_hits _ good.2.1,read_hits _ good.2.2]
  exact block_correct P α proper

def down (α : ℝ) (c : Cell) (z : ℕ) (s : Source) (child : Tree) :=
  descend α child.root.list (rank s c.list z)

theorem transfers (P : ℕ → ℝ) (α : ℝ) (proper : b < r)
    {L R : Tree} (x : Mono L.root.list) (y : Mono R.root.list) :
    let c := makeCell P b r L.root.list R.root.list
    let z := hits α c.list
    down α c z .left L = hits α L.root.list ∧
    down α c z .right R = hits α R.root.list := by
  have merged := mono_augment (sound_block P proper) x y
  dsimp only [down,makeCell]
  rw [rank_augment .left α merged,rank_augment .right α merged]
  exact ⟨descend_correct x α,descend_correct y α⟩

/-- A query visits only intersecting children. Output the summary and the
number of visited nodes, counting the root. h is the remaining tree height. -/
def walk (P : ℕ → ℝ) (α : ℝ) (b h l r z : ℕ) : Tree → Summary × ℕ
  | .leaf c => (resolve c b z,1)
  | .fork c L R =>
    if l = b ∧ r = b + 2^h then (resolve c b z,1) else
    let a := h-1
    let m := b + 2^a
    if r ≤ m then
      let x := walk P α b a l r (down α c z .left L) L
      (x.1,x.2+1)
    else if m ≤ l then
      let y := walk P α m a l r (down α c z .right R) R
      (y.1,y.2+1)
    else
      let x := walk P α b a l m (down α c z .left L) L
      let y := walk P α m a m r (down α c z .right R) R
      (combine P α l r x.1 y.1,x.2+y.2+1)

private theorem root_fork (c : Cell) (L R : Tree) : (Tree.fork c L R).root = c := rfl

theorem walk_correct (P : ℕ → ℝ) (α : ℝ) (lo : b ≤ l)
    (proper : l < r) (hi : r ≤ b + 2^h) :
    let t := build P b h
    let s := walk P α b h l r (hits α t.root.list) t
    s.1.Correct P α l r ∧ s.2 ≤ 1 + 2*h*cuts h b l r := by
  induction h generalizing b l r with
  | zero =>
    rw [pow_zero] at hi
    have e : l = b := by omega
    have f : r = b + 1 := by omega
    subst l r
    simp only [build,Tree.root,walk]
    exact ⟨resolve_correct P α (by omega) .nil .nil,by omega⟩
  | succ h ih =>
    have step : b < b+2^(h+1) := Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
    have L := (built P h b).1
    have R := (built P h (b+2^h)).1
    have B := transfers P α step (L := build P b h) (R := build P (b+2^h) h) L R
    simp only [build,root_fork,walk,Nat.add_sub_cancel]
    by_cases full : l = b ∧ r = b + 2^(h+1)
    · rw [if_pos full]
      rw [full.1,full.2]
      exact ⟨resolve_correct P α step L R, Nat.le_add_right _ _⟩
    rw [if_neg full]
    have pos : 1 ≤ cuts (h+1) b l r := by unfold cuts; split_ifs <;> omega
    rw [pow_succ] at hi
    by_cases lhs : r ≤ b + 2^h
    · rw [if_pos lhs,B.1]
      obtain ⟨good,n⟩ := ih lo proper lhs
      refine ⟨good,next_bound n ?_ pos⟩
      unfold cuts
      rw [pow_succ]
      split_ifs <;> omega
    rw [if_neg lhs]
    by_cases rhs : b + 2^h ≤ l
    · rw [if_pos rhs,B.2]
      obtain ⟨good,n⟩ := ih rhs proper (by omega)
      refine ⟨good,next_bound n ?_ pos⟩
      unfold cuts
      rw [pow_succ]
      split_ifs <;> omega
    rw [if_neg rhs,B.1,B.2]
    obtain ⟨goodL,n⟩ := ih lo (show l < b+2^h by omega) le_rfl
    obtain ⟨goodR,m⟩ := ih (le_refl (b+2^h)) (show b+2^h < r by omega) (by omega)
    refine ⟨combine_correct goodL goodR,join_bound n m ?_ pos⟩
    unfold cuts
    rw [pow_succ]
    split_ifs <;> omega

/-- Query a prebuilt tree without searching at any non-root catalog. -/
def query (P : ℕ → ℝ) (t : Tree) (h l r : ℕ) (α : ℝ) :=
  walk P α 0 h l r (rootCount α t.root.list) t

theorem root_fuel (P : ℕ → ℝ) (h : ℕ) :
    (build P 0 h).root.list.length.log2 + 1 ≤ h + 3 := by
  by_cases z : (build P 0 h).root.list.length = 0
  · simp [z]
  apply (Nat.log2_lt z).mpr
  have bound := (stored_budget P h 0 0).1
  have pos : 0 < 2^h := Nat.pow_pos (by decide)
  rw [pow_add]
  omega

/-- End-to-end statement for the explicit cascade. The only hypotheses
relate to the query bounds and containing power of two. -/
theorem accelerated_answer (x : ℕ → ℝ) (α : ℝ) {n h l r : ℕ}
    (size : n ≤ 2^h) (proper : l < r) (inside : r ≤ n) :
    let P := table x n
    let t := build P 0 h
    let a := query P t h l r α
    let s := a.1.opt
    t.root.list.length ≤ 6*2^h ∧ t.root.list.length.log2+1 ≤ h+3 ∧ a.2 ≤ 4*h+1 ∧
    l ≤ s.1 ∧ Valid r s ∧ ∀ z, l ≤ z.1 → Valid r z →
      let u := adjusted x α s.1 (len s)
      let v := adjusted x α z.1 (len z)
      v ≤ u ∧ (v = u → len s ≤ len z) ∧ (v = u → len s = len z → s.1 ≤ z.1) := by
  have root := root_correct (built (table x n) h 0).1 α
  dsimp only [query]
  rw [root]
  obtain ⟨ok,visits⟩ := walk_correct (table x n) α (h := h) (Nat.zero_le _) proper (by omega)
  have lim : cuts h 0 l r ≤ 2 := by unfold cuts; split_ifs <;> omega
  have cnt := Nat.mul_le_mul_left (2*h) lim
  have best := ok.2.2
  refine ⟨(stored_budget (table x n) h 0 0).1,root_fuel _ _,?_,best.1,best.2.1,?_⟩
  · omega
  intro z hz valid
  have big : ∀ t, Valid r t → Valid n t := fun _ h => ⟨h.1,h.2.trans inside⟩
  simp only [← value_adjusted x α (big _ best.2.1),← value_adjusted x α (big _ valid)]
  have pref := best.2.2 z hz valid
  exact ⟨pref.ge,pref.short,pref.first⟩

end FormalResearch.Discrete.Offset.Search
