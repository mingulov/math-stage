import FormalResearch.Discrete.OffsetStructure

/-!
# Three combinatorial bounds used in the packed range index

Represent an augmented list by its word of origin depths. Pair sampling takes
the shallower entry, drops any unpaired tail, and increments depth on promotion.
The proofs hold for arbitrary merge orders. They do not model bit-level access.
-/

namespace FormalResearch.Discrete.Offset.Cascade

def sample : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | a::b::t => min a b :: sample t

def promote (xs : List ℕ) := (sample xs).map (·+1)

def deep (d : ℕ) (xs : List ℕ) := (xs.filter fun x => decide (d ≤ x)).length

theorem deep_zero (xs : List ℕ) : deep 0 xs = xs.length := by
  simp [deep]

theorem deep_add (d : ℕ) (xs ys : List ℕ) :
    deep d (xs ++ ys) = deep d xs + deep d ys := by
  simp [deep]

theorem deep_perm (d : ℕ) {xs ys : List ℕ} (h : xs.Perm ys) : deep d xs = deep d ys :=
  (h.filter _).length_eq

theorem deep_cons (d a : ℕ) (xs : List ℕ) :
    deep d (a::xs) = deep d xs + if d ≤ a then 1 else 0 := by
  by_cases le : d ≤ a <;> simp [deep, le]

/-- Every deep sampled item consumes two deep child items. -/
theorem sample_bound (d : ℕ) (xs : List ℕ) :
    2 * deep d (sample xs) ≤ deep d xs := by
  induction xs using sample.induct with
  | case1 => simp [sample, deep]
  | case2 => simp [sample, deep]
  | case3 a b t ih =>
    rw [sample, deep_cons, deep_cons, deep_cons]
    split_ifs <;> omega

theorem depth_shift (d : ℕ) (xs : List ℕ) :
    deep (d+1) (xs.map (·+1)) = deep d xs := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [deep_cons, ih]

theorem promoted_bound (d : ℕ) (xs : List ℕ) :
    2 * deep (d+1) (promote xs) ≤ deep d xs := by
  rw [promote, depth_shift]
  exact sample_bound d xs

theorem promoted_length (xs : List ℕ) :
    2 * (promote xs).length ≤ xs.length := by
  simpa [promote, deep_zero] using sample_bound 0 xs

/-- Another, direct potential argument for the total length of path codes. -/
theorem promoted_sum (xs : List ℕ) :
    2 * (promote xs).sum ≤ xs.sum + xs.length := by
  induction xs using sample.induct with
  | case1 => simp [promote, sample]
  | case2 => simp [promote, sample]
  | case3 a b t ih =>
    simp only [promote, sample, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-- At most three local records per leaf of capacity. The actual merged list
may be any permutation of the concatenation for these accounting arguments. -/
inductive Catalog : ℕ → List ℕ → Prop where
  | leaf (k : ℕ) (hk : k ≤ 3) : Catalog 1 (List.replicate k 0)
  | branch {l r : ℕ} {a b xs : List ℕ} {k : ℕ}
      (left : Catalog l a) (right : Catalog r b) (hk : k ≤ 3*(l+r))
      (order : xs.Perm (List.replicate k 0 ++ promote a ++ promote b)) :
      Catalog (l+r) xs

variable {m : ℕ} {xs : List ℕ}

/-- The final augmented catalog has at most six entries per unit of capacity. -/
theorem Catalog.size (h : Catalog m xs) : xs.length ≤ 6*m := by
  induction h with
  | leaf => simp; omega
  | @branch l r a b xs k _ _ hk order ih₁ ih₂ =>
    rw [order.length_eq, List.length_append, List.length_append, List.length_replicate]
    have := promoted_length a
    have := promoted_length b
    omega

/-- Exponential origin-depth tail, with no division or rounding. -/
theorem Catalog.tail (h : Catalog m xs) (d : ℕ) : 2^d * deep d xs ≤ 6*m := by
  induction d generalizing m xs with
  | zero => simpa [deep_zero] using h.size
  | succ d ih =>
    cases h with
    | leaf => simp [deep]
    | @branch l r a b xs k left right hk order =>
      have x := Nat.mul_le_mul_left (2^d) (promoted_bound d a)
      have y := Nat.mul_le_mul_left (2^d) (promoted_bound d b)
      have xa := ih left
      have yb := ih right
      rw [deep_perm _ order, deep_add, deep_add]
      have z : deep (d+1) (List.replicate k 0) = 0 := by simp [deep]
      rw [z, zero_add, pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
      omega

theorem sum_perm {ys : List ℕ} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Catalog.path_bits (h : Catalog m xs) : xs.sum ≤ 6*m := by
  induction h with
  | leaf => simp
  | @branch l r a b xs k left right hk order ih₁ ih₂ =>
    have sa := left.size
    have sb := right.size
    have pa := promoted_sum a
    have pb := promoted_sum b
    rw [sum_perm order]
    simp
    omega

/-- For a child list of size n and a predecessor prefix of length k, let p
be just past its last promoted member (or zero). At most two further entries
of that prefix need checking. The lemma only needs p to upper-bound those marks. -/
theorem bridge_gap {n k p : ℕ} {marked : ℕ → Prop}
    (pairs : ∀ i, 2*i+1 < n → marked (2*i) ∨ marked (2*i+1))
    (inside : k ≤ n) (last : ∀ j, j < k → marked j → j < p) :
    k ≤ p+2 := by
  by_contra! h
  rcases pairs ((p+1)/2) (by omega) with x | x
  · have := last _ (by omega) x
    omega
  · have := last _ (by omega) x
    omega

end FormalResearch.Discrete.Offset.Cascade
