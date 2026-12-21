import FormalResearch.Discrete.OffsetLookup

/-!
# Bit length of all unary directories for one node

Charge every occurrence to its exact origin. The remaining cost at a
directory node of depth d scales as m/4^d for both block markers and high
parts, so the full binary directory costs O(m) bits. Empty lists and
partially filled last blocks are included.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Directory

def Entry.bits (e : Entry) := e.counts.length + e.high.length

def Table.bits : Table → ℕ
  | .empty => 0
  | .node e L R => e.bits + L.bits + R.bits

/-- A row contributes to a subtree iff its path has the indicated prefix. -/
def under (p : Path) : List Row → ℕ
  | [] => 0
  | a :: t => (if p <+: a.path then 1 else 0) + under p t

private theorem split_path (p q : Path) :
    (if p <+: q then 1 else 0) =
    (if q = p then 1 else 0) + (if p ++ [false] <+: q then 1 else 0) +
      (if p ++ [true] <+: q then 1 else 0) := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp
    | cons x t => cases x <;> simp
  | cons x p ih =>
    cases q with
    | nil => simp
    | cons y q =>
      by_cases h : x = y
      · subst y; simpa using ih q
      · simp [h,Ne.symm h]

theorem split_under (p : Path) (xs : List Row) :
    under p xs =
      (slots p xs).length + under (p++[false]) xs + under (p++[true]) xs := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [under,split_path p a.path,ih,slots,List.filter_cons,List.length_map]
    by_cases eq : a.path = p
    · simp only [eq,decide_true,if_true,List.length_cons]; omega
    · simp only [eq,decide_false,if_false,Bool.false_eq_true]; omega

private theorem all_under (xs : List Row) : under [] xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [under,ih,Nat.add_comm]

theorem chunks_bound {w : ℕ} (fuel capacity : ℕ) (xs : List Row)
    (size : xs.length ≤ capacity*w) : (chunks w xs fuel).length ≤ capacity := by
  induction capacity generalizing xs fuel with
  | zero =>
    simp only [Nat.zero_mul,Nat.le_zero,List.length_eq_zero_iff] at size
    subst xs
    cases fuel <;> simp [chunks]
  | succ capacity ih =>
    cases fuel with
    | zero => simp [chunks]
    | succ fuel =>
      rw [chunks]
      split
      · simp
      rw [List.length_cons]
      apply Nat.succ_le_succ
      apply ih
      rw [List.length_drop]
      rw [Nat.succ_mul] at size
      omega

private theorem factor {h d : ℕ} (fit : 2*d ≤ h) :
    (6:ℕ)*2^h = 6*2^(h-2*d)*4^d := by
  have eq : (2:ℕ)^h = 2^(h-2*d)*4^d := by
    rw [show (4:ℕ) = 2^2 from rfl,← pow_mul,← pow_add,Nat.sub_add_cancel fit]
  rw [eq,Nat.mul_assoc]

theorem entry_bound {P : ℕ → ℝ} {b h : ℕ} {p : Path} (shallow : 2*p.length ≤ h) :
    let xs := Origins.annotated P b h
    (payload xs p).bits ≤ 2*(slots p xs).length + 12*2^(h-2*p.length) := by
  intro xs
  let a := 6*2^(h-2*p.length)
  have bound := (stored_budget P h b 0).1
  rw [← Origins.projected,List.length_map,factor shallow] at bound
  have cnt : (groups p xs).length ≤ a := by
    unfold groups
    rw [List.length_map]
    exact chunks_bound _ _ _ bound
  have big : ∀ j ∈ (groups p xs).flatten, j ≤ a*2^p.length := by
    rw [groups_flat]
    intro j hj
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hj
    obtain ⟨hx,eq⟩ := List.mem_filter.mp mem
    have card := (Origins.authentic P b h x hx).2
    rw [of_decide_eq_true eq,factor shallow,show (4:ℕ) = 2^2 from rfl,← pow_mul,
      two_mul,pow_add (2:ℕ) p.length p.length,← Nat.mul_assoc] at card
    simpa only [a,two_mul] using (Nat.lt_of_mul_lt_mul_right card).le
  have high := Slots.high_size (2^p.length) _ _ big
  rw [Nat.mul_div_left _ (Nat.pow_pos (by decide)),groups_flat] at high
  by_cases root : p = []
  · simp [payload,root,Entry.bits]
  rw [payload,if_neg root,Entry.bits]
  dsimp only [entry]
  rw [Slots.marker_size,groups_flat]
  unfold a at *
  omega

private theorem subtree_bound (P : ℕ → ℝ) (b h depth : ℕ) (p : Path)
    (shallow : 2*(p.length + depth) ≤ h) :
    let xs := Origins.annotated P b h
    (table xs p depth).bits ≤ 2*under p xs + 24*2^(h-2*p.length) := by
  induction depth generalizing p with
  | zero =>
    have e := entry_bound (P:=P) (b:=b) (h:=h) (p:=p) (by omega)
    dsimp only [table,Table.bits] at *
    rw [split_under]
    omega
  | succ n ih =>
    have e := entry_bound (P:=P) (b:=b) (h:=h) (p:=p) (by omega)
    have l := ih (p++[false]) (by simp; omega)
    have r := ih (p++[true]) (by simp; omega)
    dsimp only [table,Table.bits] at *
    simp only [List.length_append,List.length_singleton] at l r
    have scale : (2:ℕ)^(h-2*p.length) = 2^(h-2*(p.length+1))*4 := by
      conv => lhs; arg 2; rw [show h-2*p.length = h-2*(p.length+1)+2 by omega]
      rw [pow_add,show (2:ℕ)^2 = 4 from rfl]
    rw [split_under]
    omega

/-- Includes the high parts, counts and all empty-origin block markers. -/
theorem directory_bits (P : ℕ → ℝ) (b h : ℕ) :
    (encode h (Origins.annotated P b h)).aux.bits ≤ 36*2^h := by
  have z := subtree_bound P b h (h/2) [] (by simp; omega)
  have lim := (stored_budget P h b 0).1
  rw [← Origins.projected,List.length_map] at lim
  simp only [all_under,List.length_nil,Nat.mul_zero,Nat.sub_zero] at z
  dsimp only [encode]
  omega

end FormalResearch.Discrete.Offset.Search.Directory
