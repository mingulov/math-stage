import FormalResearch.Discrete.OffsetStructure

/-!
# Canonical summaries for adjacent nonempty ranges

All coordinates are global, half-open prefix coordinates. The adjacent-block
formula handles arbitrary scores, including zero and all-negative ranges.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset

variable {P : ℕ → ℝ} {α β : ℝ} {l m r j : ℕ} {a b c d : Segment}

/-- Explicit comparison of two candidates, including both tie-breaks. -/
def pick (P : ℕ → ℝ) (α : ℝ) (a b : Segment) : Segment :=
  if value P α b < value P α a ∨ (value P α b = value P α a ∧
      (len a < len b ∨ (len a = len b ∧ a.1 ≤ b.1))) then a else b

theorem pick_spec (P : ℕ → ℝ) (α : ℝ) (a b : Segment) :
    let z := pick P α a b
    (z = a ∨ z = b) ∧ Prefer P α z a ∧ Prefer P α z b := by
  unfold pick
  split
  · next h =>
      refine ⟨.inl rfl, Prefer.refl _ _ _, ?_⟩
      rcases h with h | ⟨he,h⟩
      · exact ⟨h.le, fun eq => (h.ne eq).elim, fun eq => (h.ne eq).elim⟩
      · exact ⟨he.le, fun _ => by omega, fun _ _ => by omega⟩
  · next h =>
      refine ⟨.inr rfl, ?_, Prefer.refl _ _ _⟩
      refine ⟨le_of_not_gt (fun he => h (.inl he)), ?_, ?_⟩
      · intro he
        exact le_of_not_gt fun hlt => h (.inr ⟨he.symm, .inl hlt⟩)
      · intro he eq
        exact le_of_not_gt fun hlt => h (.inr ⟨he.symm, .inr ⟨eq.symm, hlt.le⟩⟩)

/-- Concatenating independently selected adjacent winners preserves preference.
The score and length are additive; the left piece fixes the start. -/
theorem Prefer.concat (ab : Prefer P α a b) (cd : Prefer P α c d)
    (am : a.2 = m) (bm : b.2 = m) (cm : c.1 = m) (dm : d.1 = m)
    (aa : a.1 ≤ a.2) (bb : b.1 ≤ b.2) (cc : c.1 ≤ c.2) (dd : d.1 ≤ d.2) :
    Prefer P α (a.1,c.2) (b.1,d.2) := by
  have sax : value P α (a.1,c.2) = value P α a + value P α c := by
    simp only [value, am, cm]
    exact score_split P α (j := m) (by omega) (by omega)
  have sbx : value P α (b.1,d.2) = value P α b + value P α d := by
    simp only [value, bm, dm]
    exact score_split P α (j := m) (by omega) (by omega)
  have eqs (he : value P α (b.1,d.2) = value P α (a.1,c.2)) :
      value P α b = value P α a ∧ value P α d = value P α c := by
    rw [sax,sbx] at he
    exact ⟨le_antisymm ab.ge (le_of_not_gt fun h => (add_lt_add_of_lt_of_le h cd.ge).ne he),
      le_antisymm cd.ge (le_of_not_gt fun h => (add_lt_add_of_le_of_lt ab.ge h).ne he)⟩
  refine ⟨by rw [sax,sbx]; exact add_le_add ab.ge cd.ge, ?_, ?_⟩
  · intro he
    have := ab.short (eqs he).1
    have := cd.short (eqs he).2
    simp only [len] at *
    omega
  · intro he hl
    have ha := ab.short (eqs he).1
    have hc := cd.short (eqs he).2
    apply ab.first (eqs he).1
    simp only [len] at *
    omega

def PrefixLeader (P : ℕ → ℝ) (α : ℝ) (l r : ℕ) (s : Segment) : Prop :=
  s.1 = l ∧ Valid r s ∧ ∀ z, z.1 = l → Valid r z → Prefer P α s z

def SuffixLeader (P : ℕ → ℝ) (α : ℝ) (l r : ℕ) (s : Segment) : Prop :=
  s.2 = r ∧ l ≤ s.1 ∧ s.1 < s.2 ∧ ∀ z : Segment, z.2 = r → l ≤ z.1 → z.1 < z.2 → Prefer P α s z

theorem PrefixLeader.adjacent (left : PrefixLeader P α l m a)
    (right : PrefixLeader P α m r b) :
    PrefixLeader P α l r (pick P α a (l,b.2)) := by
  obtain ⟨al,⟨aa,am⟩,la⟩ := left
  obtain ⟨bm,⟨bb,br⟩,lb⟩ := right
  obtain ⟨choice,u,v⟩ := pick_spec P α a (l,b.2)
  refine ⟨?_, ?_, ?_⟩
  · rcases choice with e|e <;> simp [e, al]
  · rcases choice with e|e <;> rw [e] <;> simp only [Valid] <;> omega
  · rintro ⟨i,k⟩ hi ⟨hk,kr⟩
    change i = l at hi
    subst i
    by_cases small : k ≤ m
    · exact u.trans (la _ rfl ⟨hk,small⟩)
    · apply v.trans
      exact (Prefer.refl P α (l,m)).concat (lb (m,k) rfl ⟨by omega, kr⟩)
        rfl rfl bm rfl (by dsimp; omega) (by dsimp; omega) bb.le (by dsimp; omega)

theorem SuffixLeader.adjacent (left : SuffixLeader P α l m a)
    (right : SuffixLeader P α m r b) :
    SuffixLeader P α l r (pick P α b (a.1,r)) := by
  obtain ⟨am,al,aa,la⟩ := left
  obtain ⟨br,bm,bb,lb⟩ := right
  obtain ⟨choice,u,v⟩ := pick_spec P α b (a.1,r)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases choice with e|e <;> simp [e, br]
  · rcases choice with e|e <;> rw [e] <;> (try dsimp) <;> omega
  · rcases choice with e|e <;> rw [e] <;> (try dsimp) <;> omega
  · rintro ⟨i,k⟩ hk li ik
    change k = r at hk
    subst k
    by_cases small : m ≤ i
    · exact u.trans (lb _ rfl small ik)
    · apply v.trans
      exact (la (i,m) rfl li (by dsimp; omega)).concat (Prefer.refl P α (m,r))
        am rfl rfl rfl aa.le (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)

theorem LocalLeader.adjacent (left : LocalLeader P α l m a)
    (right : LocalLeader P α m r b)
    (suffix : SuffixLeader P α l m c) (pre : PrefixLeader P α m r d) :
    LocalLeader P α l r (pick P α (pick P α a b) (c.1,d.2)) := by
  obtain ⟨al,⟨aa,am⟩,la⟩ := left
  obtain ⟨bm,⟨bb,br⟩,lb⟩ := right
  obtain ⟨cm,cl,cc,lc⟩ := suffix
  obtain ⟨dm,⟨dd,dr⟩,ld⟩ := pre
  obtain ⟨ab,u,v⟩ := pick_spec P α a b
  obtain ⟨choice,s,t⟩ := pick_spec P α (pick P α a b) (c.1,d.2)
  have shape : ∀ z : Segment, z = pick P α a b ∨ z = (c.1,d.2) →
      l ≤ z.1 ∧ Valid r z := by
    intro z h
    rcases h with e|e
    · rw [e]
      rcases ab with e|e <;> rw [e] <;> simp only [Valid] <;> omega
    · rw [e]
      simp only [Valid]
      omega
  refine ⟨(shape _ choice).1, (shape _ choice).2, ?_⟩
  rintro ⟨i,k⟩ li ⟨ik,kr⟩
  change l ≤ i at li
  change i < k at ik
  change k ≤ r at kr
  by_cases first : k ≤ m
  · exact s.trans (u.trans (la _ li ⟨ik,first⟩))
  by_cases second : m ≤ i
  · exact s.trans (v.trans (lb _ second ⟨ik,kr⟩))
  apply t.trans
  exact (lc (i,m) rfl li (by dsimp; omega)).concat (ld (m,k) rfl ⟨by dsimp; omega,kr⟩)
    cm rfl dm rfl cc.le (by dsimp; omega) dd.le (by dsimp; omega)

structure Summary where
  pre : Segment
  suf : Segment
  opt : Segment

def Summary.Correct (x : Summary) (P : ℕ → ℝ) (α : ℝ) (l r : ℕ) : Prop :=
  PrefixLeader P α l r x.pre ∧ SuffixLeader P α l r x.suf ∧ LocalLeader P α l r x.opt

def combine (P : ℕ → ℝ) (α : ℝ) (l r : ℕ) (x y : Summary) : Summary :=
  ⟨pick P α x.pre (l,y.pre.2), pick P α y.suf (x.suf.1,r),
    pick P α (pick P α x.opt y.opt) (x.suf.1,y.pre.2)⟩

theorem combine_correct {x y : Summary}
    (a : x.Correct P α l m) (b : y.Correct P α m r) :
    (combine P α l r x y).Correct P α l r :=
  ⟨a.1.adjacent b.1, a.2.1.adjacent b.2.1, a.2.2.adjacent b.2.2 a.2.1 b.1⟩

/-- Reindex any local canonical answer by subtracting the left boundary. -/
theorem LocalLeader.rebase (h : LocalLeader P α l r a) :
    Leader (fun i => P (i+l)) α (r-l) (a.1-l,a.2-l) := by
  obtain ⟨hl,⟨ha,hr⟩,hp⟩ := h
  refine ⟨⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
  rintro ⟨i,k⟩ ⟨hik,hk⟩
  change i < k at hik
  change k ≤ r-l at hk
  have cmp := hp (i+l,k+l) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
  have hx : a.2-l-(a.1-l) = a.2-a.1 := by omega
  have hy : k+l-(i+l) = k-i := by omega
  obtain ⟨w,u,v⟩ := cmp
  constructor
  · simpa only [value, score, hx, Nat.sub_add_cancel hl,
      Nat.sub_add_cancel (hl.trans ha.le), hy] using w
  · intro he
    simp only [value, score, hx, len, Nat.sub_add_cancel hl,
      Nat.sub_add_cancel (hl.trans ha.le), hy] at u he ⊢
    exact u he
  · intro he eq
    simp only [value, score, hx, len, Nat.sub_add_cancel hl,
      Nat.sub_add_cancel (hl.trans ha.le), hy] at v he eq ⊢
    have := v he eq
    omega

/-- The order-of-crossings lemma applies inside every local catalog, not just
a whole input starting at coordinate zero. -/
theorem LocalLeader.crossing_order (x : LocalLeader P α l r a)
    (y : LocalLeader P β l r b) (ax : a.1 < j) (xb : j < a.2)
    (by' : b.1 < j) (yb : j < b.2) (short : len b < len a) :
    a.1 ≤ b.1 ∧ b.2 ≤ a.2 := by
  have al := x.1
  have bl := y.1
  unfold len at short
  have h := x.rebase.shortest.crossing_order y.rebase.shortest (j := j-l)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega)
  dsimp at h
  omega

/-- A proved local catalog lookup from a global prefix function, including
the coordinate conversion used in the subblock representation. -/
def unrestricted (P : ℕ → ℝ) (α : ℝ) (l r : ℕ) : Segment :=
  let Q := fun i => P (i+l)
  let ans := (envelope Q (lines Q (r-l))).1.pack.query α
  (ans.1+l,ans.2+l)

theorem unrestricted_correct (P : ℕ → ℝ) (α : ℝ) (hlr : l < r) :
    LocalLeader P α l r (unrestricted P α l r) := by
  let Q := fun i => P (i+l)
  let ans := (envelope Q (lines Q (r-l))).1.pack.query α
  have idx : Leader Q α (r-l) ans := by
    have spec := all_offsets_envelope Q (r-l) (by omega)
    unfold ans
    rw [spec.1.query_eq]
    exact spec.2.2 α
  change LocalLeader P α l r (ans.1+l,ans.2+l)
  obtain ⟨⟨a,b⟩,cmp⟩ := idx
  refine ⟨by dsimp; omega, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
  rintro ⟨i,k⟩ hi ⟨hik,hk⟩
  change l ≤ i at hi
  change i < k at hik
  change k ≤ r at hk
  obtain ⟨w,u,v⟩ := cmp (i-l,k-l) ⟨by dsimp; omega, by dsimp; omega⟩
  have hx : ans.2+l-(ans.1+l) = ans.2-ans.1 := by omega
  have hy : k-l-(i-l) = k-i := by omega
  constructor
  · simpa only [Q, value, score, hx, hy, Nat.sub_add_cancel hi,
      Nat.sub_add_cancel (hi.trans hik.le)] using w
  · intro he
    simp only [Q, value, score, len, hx, hy, Nat.sub_add_cancel hi,
      Nat.sub_add_cancel (hi.trans hik.le)] at u he ⊢
    exact u he
  · intro he eq
    simp only [Q, value, score, len, hx, hy, Nat.sub_add_cancel hi,
      Nat.sub_add_cancel (hi.trans hik.le)] at v he eq ⊢
    have := v he eq
    omega

end FormalResearch.Discrete.Offset
