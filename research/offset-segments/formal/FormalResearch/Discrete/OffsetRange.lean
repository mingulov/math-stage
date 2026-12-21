import FormalResearch.Discrete.OffsetSummary

/-!
# Semantic correctness of range queries

Construct all three local catalogs and use their ordinary binary searches.
A cover supplies a tree of adjacent blocks. The theorem below is independent
of how the cover is obtained or how a compressed cascade implements lookups.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset

variable {l m r k n : ℕ} {a : Segment}

private def edge (l r : ℕ) (isPre : Bool) (k : ℕ) : Segment :=
  if isPre then (l,l+k) else (r-k,r)

def anchored (l r : ℕ) (isPre : Bool) : ℕ → List Segment
  | 0 => []
  | k+1 => edge l r isPre (k+1) :: anchored l r isPre k

theorem anchored_mem (isPre : Bool) (hk : k ≤ r-l) :
    a ∈ anchored l r isPre k ↔
      l ≤ a.1 ∧ a.1 < a.2 ∧ a.2 ≤ r ∧ len a ≤ k ∧
        (if isPre then a.1 = l else a.2 = r) := by
  induction k with
  | zero =>
    simp only [anchored, List.not_mem_nil, false_iff, len]
    omega
  | succ k ih =>
    rw [anchored, List.mem_cons, ih (by omega)]
    rcases a with ⟨i,j⟩
    cases isPre <;> simp [edge,len] <;> omega

theorem anchored_sorted (isPre : Bool) (hk : k ≤ r-l) :
    Descending (anchored l r isPre k) := by
  induction k with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    rw [anchored]
    refine List.pairwise_cons.mpr ⟨?_,ih (by omega)⟩
    intro z hz
    obtain ⟨_,_,_,le,_⟩ := (anchored_mem isPre (by omega : k ≤ r-l)).mp hz
    have eq : len (edge l r isPre (k+1)) = k+1 := by
      cases isPre <;> simp [edge,len]
      omega
    exact eq.symm ▸ Nat.lt_succ_of_le le

def anchoredIndex (P : ℕ → ℝ) (l r : ℕ) (isPre : Bool) : Index :=
  (envelope P (anchored l r isPre (r-l))).1.pack

theorem anchoredIndex_correct (P : ℕ → ℝ) (α : ℝ) (isPre : Bool) (hlr : l < r) :
    let ans := (anchoredIndex P l r isPre).query α
    if isPre then PrefixLeader P α l r ans else SuffixLeader P α l r ans := by
  have hm := fun (z : Segment) => anchored_mem (a := z) isPre (le_refl (r-l))
  have ne : anchored l r isPre (r-l) ≠ [] := by
    intro h
    have mem : (l,r) ∈ anchored l r isPre (r-l) := by
      rw [hm]
      simp [len,hlr]
    rw [h] at mem
    contradiction
  obtain ⟨well,_,sem⟩ := envelope_correct P _ ne (anchored_sorted _ le_rfl)
  unfold anchoredIndex
  rw [well.query_eq]
  obtain ⟨mem,pref⟩ := sem α
  obtain ⟨lo,lt,hi,_,side⟩ := (hm _).mp mem
  split
  · next e =>
    rw [if_pos e] at side
    refine ⟨side,⟨lt,hi⟩,?_⟩
    intro z zl valid
    apply pref
    rw [hm, if_pos e]
    obtain ⟨zlt,zhi⟩ := valid
    exact ⟨zl.ge,zlt,zhi,by unfold len; omega,zl⟩
  · next e =>
    rw [if_neg e] at side
    refine ⟨side,lo,lt,?_⟩
    intro z zr zlo zlt
    apply pref
    rw [hm, if_neg e]
    exact ⟨zlo,zlt,zr.le,by unfold len; omega,zr⟩

/-- Two anchored catalogs in global coordinates and an unrestricted catalog
in coordinates relative to the left endpoint. -/
structure BlockIndex where
  pre : Index
  suf : Index
  opt : Index

def buildBlock (P : ℕ → ℝ) (l r : ℕ) : BlockIndex :=
  let Q := fun i => P (i+l)
  ⟨anchoredIndex P l r true, anchoredIndex P l r false,
    (envelope Q (lines Q (r-l))).1.pack⟩

def BlockIndex.query (v : BlockIndex) (l : ℕ) (α : ℝ) : Summary :=
  let t := v.opt.query α
  ⟨v.pre.query α, v.suf.query α, (t.1+l,t.2+l)⟩

theorem block_correct (P : ℕ → ℝ) (α : ℝ) (hlr : l < r) :
    ((buildBlock P l r).query l α).Correct P α l r := by
  exact ⟨by simpa [BlockIndex.query,buildBlock] using anchoredIndex_correct P α true hlr,
    by simpa [BlockIndex.query,buildBlock] using anchoredIndex_correct P α false hlr,
    unrestricted_correct P α hlr⟩

/-- Leaves are nonempty blocks; a branch joins two adjacent subcovers. -/
inductive Cover : ℕ → ℕ → Type
  | leaf {l r : ℕ} (proper : l < r) : Cover l r
  | join {l m r : ℕ} (left : Cover l m) (right : Cover m r) : Cover l r

def Cover.query (P : ℕ → ℝ) (α : ℝ) {l r : ℕ} : Cover l r → Summary
  | .leaf _ => (buildBlock P l r).query l α
  | .join a b => combine P α l r (a.query P α) (b.query P α)

theorem Cover.correct (P : ℕ → ℝ) (α : ℝ) (c : Cover l r) :
    (c.query P α).Correct P α l r := by
  induction c with
  | leaf h => exact block_correct P α h
  | join _ _ ih₁ ih₂ => exact combine_correct ih₁ ih₂

/-- Raw-input statement for any cover. It implies correctness of the
semantic range operation, not a time or space bound for its realization. -/
theorem range_answer (x : ℕ → ℝ) (α : ℝ) (hr : r ≤ n) (c : Cover l r) :
    let s := (c.query (table x n) α).opt
    l ≤ s.1 ∧ Valid r s ∧ ∀ z, l ≤ z.1 → Valid r z →
      let u := adjusted x α s.1 (len s)
      let v := adjusted x α z.1 (len z)
      v ≤ u ∧ (v = u → len s ≤ len z) ∧ (v = u → len s = len z → s.1 ≤ z.1) := by
  have h := (c.correct (table x n) α).2.2
  refine ⟨h.1,h.2.1,?_⟩
  intro z hz valid
  have big : ∀ t, Valid r t → Valid n t := fun _ h => ⟨h.1, h.2.trans hr⟩
  simp only [← value_adjusted x α (big _ h.2.1),← value_adjusted x α (big _ valid)]
  have pref := h.2.2 z hz valid
  exact ⟨pref.ge,pref.short,pref.first⟩

end FormalResearch.Discrete.Offset
