import FormalResearch.Discrete.OffsetRange

/-!
# Canonical query cover in a complete binary interval tree

The visited nodes are exactly the recursive calls. We count a visit even
when stopping at a whole node, but do not count disjoint children.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset

/-- A trace witnesses that every emitted leaf is a complete dyadic block.
The indices are height, base address, the typed cover and the visit count. -/
inductive Trace : ℕ → ℕ → {l r : ℕ} → Cover l r → ℕ → Prop where
  | whole {h b l r : ℕ} (proper : l < r) (lo : l = b) (hi : r = b + 2^h) :
    Trace h b (.leaf proper) 1
  | left {h b l r t : ℕ} {a : Cover l r} (sub : Trace h b a t) :
    Trace (h+1) b a (t+1)
  | right {h b l r t : ℕ} {a : Cover l r} (sub : Trace h (b+2^h) a t) :
    Trace (h+1) b a (t+1)
  | both {h b l r t s : ℕ} {a : Cover l (b+2^h)} {c : Cover (b+2^h) r}
      (lhs : Trace h b a t) (rhs : Trace h (b+2^h) c s) :
    Trace (h+1) b (.join a c) (t+s+1)

/-- Count the endpoints that are strictly inside this node. -/
def cuts (h b l r : ℕ) : ℕ :=
  (if b < l then 1 else 0) + (if r < b + 2^h then 1 else 0)

structure Plan (h b l r : ℕ) where
  cover : Cover l r
  visits : ℕ
  trace : Trace h b cover visits
  bound : visits ≤ 1 + 2*h*cuts h b l r

theorem next_bound {h t e d : ℕ} (prior : t ≤ 1 + 2*h*e)
    (smaller : e ≤ d) (pos : 1 ≤ d) : t+1 ≤ 1 + 2*(h+1)*d := by
  have := Nat.mul_le_mul_left (2*h) smaller
  rw [Nat.mul_add, Nat.add_mul]
  omega

theorem join_bound {h t s e f d : ℕ} (lt : t ≤ 1 + 2*h*e)
    (rt : s ≤ 1 + 2*h*f) (same : e+f=d) (pos : 1 ≤ d) :
    t+s+1 ≤ 1 + 2*(h+1)*d := by
  have x : 2*h*e + 2*h*f = 2*h*d := by rw [← Nat.mul_add, same]
  rw [Nat.mul_add, Nat.add_mul]
  omega

/-- Recurse only into intersecting children and stop at fully contained nodes.
The two endpoint flags pay for at most two new visits per boundary per level. -/
def makePlan (h b l r : ℕ) (lo : b ≤ l) (proper : l < r) (hi : r ≤ b + 2^h) :
    Plan h b l r := by
  induction h generalizing b l r with
  | zero =>
    simp only [pow_zero] at hi
    exact ⟨.leaf proper,1,.whole proper (by omega) (by simp; omega),by omega⟩
  | succ h ih =>
    by_cases full : l = b ∧ r = b + 2^(h+1)
    · exact ⟨.leaf proper,1,.whole proper full.1 full.2,by omega⟩
    have pos : 1 ≤ cuts (h+1) b l r := by unfold cuts; split_ifs <;> omega
    rw [pow_succ] at hi
    by_cases inLeft : r ≤ b + 2^h
    · let q := ih b l r lo proper inLeft
      refine ⟨q.cover,q.visits+1,.left q.trace,next_bound q.bound ?_ pos⟩
      unfold cuts
      rw [pow_succ]
      split_ifs <;> omega
    by_cases inRight : b + 2^h ≤ l
    · let q := ih (b+2^h) l r inRight proper (by omega)
      refine ⟨q.cover,q.visits+1,.right q.trace,next_bound q.bound ?_ pos⟩
      unfold cuts
      rw [pow_succ]
      split_ifs <;> omega
    let x := ih b l (b+2^h) lo (by omega) (le_refl _)
    let y := ih (b+2^h) (b+2^h) r (le_refl _) (by omega) (by omega)
    refine ⟨.join x.cover y.cover, x.visits+y.visits+1, .both x.trace y.trace,
      join_bound x.bound y.bound ?_ pos⟩
    unfold cuts
    rw [pow_succ]
    split_ifs <;> omega

/-- For any sufficient tree height, a fixed logarithmic visit budget and the
semantic answer follow directly from the raw query endpoints and array. -/
theorem dyadic_answer (x : ℕ → ℝ) (α : ℝ) {n h l r : ℕ}
    (size : n ≤ 2^h) (proper : l < r) (inside : r ≤ n) :
    let plan := makePlan h 0 l r (Nat.zero_le _) proper (by omega)
    let s := (plan.cover.query (table x n) α).opt
    Trace h 0 plan.cover plan.visits ∧ plan.visits ≤ 4*h+1 ∧
    l ≤ s.1 ∧ Valid r s ∧ ∀ z, l ≤ z.1 → Valid r z →
      let u := adjusted x α s.1 (len s)
      let v := adjusted x α z.1 (len z)
      v ≤ u ∧ (v = u → len s ≤ len z) ∧ (v = u → len s = len z → s.1 ≤ z.1) := by
  intro plan s
  refine ⟨plan.trace,?_,range_answer x α inside plan.cover⟩
  have two : cuts h 0 l r ≤ 2 := by unfold cuts; split_ifs <;> omega
  have := Nat.mul_le_mul_left (2*h) two
  have := plan.bound
  omega

end FormalResearch.Discrete.Offset
