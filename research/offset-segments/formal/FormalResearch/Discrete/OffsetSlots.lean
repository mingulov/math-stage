import FormalResearch.Discrete.OffsetCascade

/-!
# Direct decoding of a shallow origin's slot

A proof about actual list-of-bit encodings, not a rank/select time bound.
For one fixed origin, the input is its subsequence of source slots, partitioned
by destination blocks (empty blocks allowed). The decoder reads a zero-based
block number, a within-block rank and the low part of a source slot.
-/

namespace FormalResearch.Discrete.Offset.Slots

/-- Zero-based select in a logical bit vector. On missing ones return its length.
The decoding lemmas always address present ones. -/
def select : ℕ → List Bool → ℕ
  | _, [] => 0
  | i, false::t => select i t + 1
  | 0, true::_ => 0
  | i+1, true::t => select i t + 1

theorem select_zeros (n i : ℕ) (t : List Bool) :
    select i (List.replicate n false ++ t) = n + select i t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, select, ih]
    omega

/-- One delimiter followed by one zero per occurrence in that block. -/
def markers : List (List ℕ) → List Bool
  | [] => []
  | b::t => true :: (List.replicate b.length false ++ markers t)

theorem marker_size (xs : List (List ℕ)) :
    (markers xs).length = xs.length + xs.flatten.length := by
  induction xs with
  | nil => rfl
  | cons b t ih => simp [markers, ih]; omega

/-- The selected delimiter counts all entries of earlier blocks. -/
theorem marker_select (pre post : List (List ℕ)) (b : List ℕ) :
    select pre.length (markers (pre ++ b::post)) = pre.length + pre.flatten.length := by
  induction pre with
  | nil => simp [markers, select]
  | cons b t ih =>
    rw [List.cons_append, markers, List.length_cons, select, select_zeros, ih]
    simp only [List.flatten_cons, List.length_append]
    omega

/-- Starting at base k, encode the nonnegative differences of the running
maximum with zero runs terminated by ones. On sorted inputs this is the usual
difference code for the original values. -/
def gaps (k : ℕ) : List ℕ → List Bool
  | [] => []
  | x::xs => List.replicate (x-k) false ++ true :: gaps (max x k) xs

theorem gap_size (xs : List ℕ) (k limit : ℕ) (hk : k ≤ limit)
    (bound : ∀ x ∈ xs, x ≤ limit) :
    (gaps k xs).length + k ≤ xs.length + limit := by
  induction xs generalizing k with
  | nil => simpa [gaps]
  | cons x t ih =>
    rw [List.forall_mem_cons] at bound
    have := ih (max x k) (by omega) bound.2
    rw [gaps, List.length_append, List.length_replicate, List.length_cons,
      List.length_cons]
    omega

theorem gap_select (pre post : List ℕ) (k j : ℕ) (hk : k ≤ j)
    (prior : ∀ x ∈ pre, x ≤ j) :
    select pre.length (gaps k (pre ++ j::post)) + k = pre.length + j := by
  induction pre generalizing k with
  | nil =>
    simp only [List.nil_append, List.length_nil, gaps, select_zeros, select]
    omega
  | cons x t ih =>
    rw [List.forall_mem_cons] at prior
    have := ih (max x k) (by omega) prior.2
    rw [List.cons_append, gaps, List.length_cons, select_zeros, select]
    omega

/-- The second directory stores the high parts by unary differences. -/
def high (r : ℕ) (blocks : List (List ℕ)) :=
  gaps 0 (blocks.flatten.map (· / r))

def rankAt (bits : List Bool) (block u : ℕ) : ℕ :=
  select block bits - block + u

def slotAt (bits : List Bool) (r i low : ℕ) : ℕ :=
  r * (select i bits - i) + low

/-- Decoding an actual member of a block returns its original slot. Only
earlier slots must be ≤ j; no regularity of later slots is needed. -/
theorem source_roundtrip (pre post : List (List ℕ)) (left right : List ℕ)
    (r j : ℕ) (prior : ∀ x ∈ pre.flatten ++ left, x ≤ j) :
    let blocks := pre ++ (left ++ j::right)::post
    let i := rankAt (markers blocks) pre.length left.length
    i = pre.flatten.length + left.length ∧
      slotAt (high r blocks) r i (j % r) = j := by
  dsimp only [rankAt]
  rw [marker_select, Nat.add_sub_cancel_left]
  refine ⟨rfl, ?_⟩
  let before := (pre.flatten ++ left).map (· / r)
  let after := (right ++ post.flatten).map (· / r)
  have past : ∀ x ∈ before, x ≤ j / r := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact Nat.div_le_div_right (prior w hw)
  have decode := gap_select before after 0 (j / r) (Nat.zero_le _) past
  have hn : before.length = pre.flatten.length + left.length := by
    simp only [before, List.length_map, List.length_append]
  have code : high r (pre ++ (left ++ j::right)::post) =
      gaps 0 (before ++ j/r::after) := by
    simp [high, before, after, List.append_assoc]
  unfold slotAt
  rw [code, ← hn]
  rw [Nat.add_zero] at decode
  rw [decode, Nat.add_sub_cancel_left, Nat.div_add_mod]

/-- Accounting for the high-part bitvector. -/
theorem high_size (r bound : ℕ) (blocks : List (List ℕ))
    (ok : ∀ x ∈ blocks.flatten, x ≤ bound) :
    (high r blocks).length ≤ blocks.flatten.length + bound / r := by
  have lim : ∀ y ∈ blocks.flatten.map (· / r), y ≤ bound / r := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact Nat.div_le_div_right (ok x hx)
  simpa only [high, List.length_map, Nat.add_zero] using gap_size _ 0 _ (Nat.zero_le _) lim

/-- The extra slot bits needed in the deep case fit in the reserved field. -/
theorem deep_slot (d h j : ℕ) (deep : h < 2*d) (card : j * 2^d < 6*2^h) :
    j < 2^(3*d) := by
  have hd : 1 ≤ d := by omega
  have z : 2^(h+1) ≤ 2^(d+d) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ, pow_add] at z
  have hj : j < 3*2^d := by
    suffices j * 2^d < 3*2^d * 2^d by exact Nat.lt_of_mul_lt_mul_right this
    rw [Nat.mul_assoc]
    omega
  have m : (2:ℕ)^(d+2) ≤ 2^(3*d) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at m
  omega

end FormalResearch.Discrete.Offset.Slots
