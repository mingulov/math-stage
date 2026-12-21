import FormalResearch.Discrete.OffsetDensity

/-!
# Length buckets and the canonical tie-break

One indexed update per candidate and a descending traversal of n+1 slots
suffice. The comparison used for a fixed length is independent of α.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset

abbrev Segment := ℕ × ℕ
def len (x : Segment) := x.2 - x.1
def value (P : ℕ → ℝ) (α : ℝ) (x : Segment) := score P α x.1 x.2
def Valid (n : ℕ) (x : Segment) : Prop := x.1 < x.2 ∧ x.2 ≤ n

/-- Higher score first, then shorter length, then earlier start. -/
structure Prefer (P : ℕ → ℝ) (α : ℝ) (x y : Segment) : Prop where
  ge : value P α y ≤ value P α x
  short : value P α y = value P α x → len x ≤ len y
  first : value P α y = value P α x → len x = len y → x.1 ≤ y.1

def Leader (P : ℕ → ℝ) (α : ℝ) (n : ℕ) (x : Segment) : Prop :=
  Valid n x ∧ ∀ y, Valid n y → Prefer P α x y

variable {P : ℕ → ℝ} {α : ℝ} {x y z : Segment} {xs : List Segment} {n i k : ℕ}

theorem Prefer.refl (P : ℕ → ℝ) (α : ℝ) (x : Segment) : Prefer P α x x :=
  ⟨le_rfl,fun _ => le_rfl,fun _ _ => le_rfl⟩

theorem Prefer.trans (h : Prefer P α x y) (g : Prefer P α y z) : Prefer P α x z := by
  have eqs (he : value P α z = value P α x) :
      value P α y = value P α x ∧ value P α z = value P α y :=
    ⟨le_antisymm h.ge (he.ge.trans g.ge),le_antisymm g.ge (h.ge.trans he.ge)⟩
  refine ⟨g.ge.trans h.ge,fun he =>
    (h.short (eqs he).1).trans (g.short (eqs he).2),?_⟩
  intro he hl
  obtain ⟨hy,hz⟩ := eqs he
  have := h.short hy
  have := g.short hz
  exact (h.first hy (by omega)).trans (g.first hz (by omega))

theorem Prefer.total (P : ℕ → ℝ) (α : ℝ) (x y : Segment) :
    Prefer P α x y ∨ Prefer P α y x := by
  rcases lt_trichotomy (value P α x) (value P α y) with h | h | h
  · exact .inr ⟨h.le,fun he => (h.ne he).elim,fun he => (h.ne he).elim⟩
  · rcases lt_trichotomy (len x) (len y) with g | g | g
    · exact .inl ⟨h.ge,fun _ => g.le,fun _ he => (g.ne he).elim⟩
    · rcases le_total x.1 y.1 with k | k
      · exact .inl ⟨h.ge,fun _ => g.le,fun _ _ => k⟩
      · exact .inr ⟨h.le,fun _ => g.ge,fun _ _ => k⟩
    · exact .inr ⟨h.le,fun _ => g.le,fun _ he => (g.ne he).elim⟩
  · exact .inl ⟨h.le,fun he => (h.ne he).elim,fun he => (h.ne he).elim⟩

theorem Prefer.shift (h : Prefer P 0 x y) (eq : len x = len y) (α : ℝ) :
    Prefer P α x y := by
  have line (s : Segment) : value P α s = value P 0 s - α * (len s : ℝ) := by
    simp [value,score,len]
  refine ⟨?_,fun _ => eq.le,?_⟩
  · rw [line x,line y,eq]
    exact sub_le_sub_right h.ge _
  · intro he _
    rw [line x,line y,eq] at he
    exact h.first (sub_left_inj.mp he) eq

theorem Leader.shortest (h : Leader P α n x) : Shortest P α n x.1 x.2 :=
  ⟨h.1.1,h.1.2,fun i j hi hj => (h.2 (i,j) ⟨hi,hj⟩).ge,
    fun i j hi hj => (h.2 (i,j) ⟨hi,hj⟩).short⟩

/-- Existence by finite comparison. This enumeration is used only in the proof;
none of its work is part of the index. -/
theorem exists_leader (P : ℕ → ℝ) (α : ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ x, Leader P α n x := by
  let all := (List.range n).flatMap fun i =>
    ((List.range (n+1)).filter fun j => decide (i < j)).map fun j => (i,j)
  have mem (x : Segment) : x ∈ all ↔ Valid n x := by
    rcases x with ⟨i,j⟩
    simp [all,List.mem_flatMap,Valid]
    omega
  have aux (xs : List Segment) (hne : xs ≠ []) :
      ∃ x ∈ xs, ∀ y ∈ xs, Prefer P α x y := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      by_cases h : xs = []
      · subst xs
        exact ⟨x,by simp,fun y hy => by simpa [List.mem_singleton.mp hy] using Prefer.refl P α x⟩
      obtain ⟨z,hz,g⟩ := ih h
      rcases Prefer.total P α x z with he | he
      · refine ⟨x,by simp,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Prefer.refl _ _ _
        · exact he.trans (g _ hy)
      · refine ⟨z,List.mem_cons_of_mem _ hz,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact he
        · exact g _ hy
  have m := (mem (0,1)).mpr ⟨by decide,hn⟩
  obtain ⟨x,hx,h⟩ := aux all (by intro h; rw [h] at m; contradiction)
  exact ⟨x,(mem x).mp hx,fun y hy => h y ((mem y).mpr hy)⟩

abbrev Table := Array (Option Segment)

/-- Retain the greatest unadjusted score and then the earliest start. -/
def choose (P : ℕ → ℝ) (x : Segment) : Option Segment → Option Segment
  | none => some x
  | some y =>
    if value P 0 y < value P 0 x ∨ (value P 0 y = value P 0 x ∧ x.1 ≤ y.1)
    then some x else some y

def fill (P : ℕ → ℝ) (n : ℕ) : List Segment → Table
  | [] => Array.replicate (n+1) none
  | x :: xs => (fill P n xs).modify (len x) (choose P x)

def Slot (P : ℕ → ℝ) (xs : List Segment) (i : ℕ) (v : Option Segment) : Prop :=
  (∀ x, v = some x → x ∈ xs ∧ len x = i) ∧
  ∀ y ∈ xs, len y = i → ∃ x, v = some x ∧ Prefer P 0 x y

theorem Slot.add {v : Option Segment} (h : Slot P xs i v) (hx : len x = i) :
    Slot P (x::xs) i (choose P x v) := by
  cases v with
  | none =>
    refine ⟨?_,?_⟩
    · intro z hz
      have := Option.some.inj hz
      subst z
      exact ⟨by simp,hx⟩
    · intro y hy hlen
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨y,rfl,Prefer.refl _ _ _⟩
      · obtain ⟨_,he,_⟩ := h.2 y hy hlen
        contradiction
  | some z =>
    obtain ⟨hz,hzi⟩ := h.1 z rfl
    have old : ∀ y ∈ xs, len y = i → Prefer P 0 z y := by
      intro y hy hlen
      obtain ⟨w,he,hw⟩ := h.2 y hy hlen
      exact Option.some.inj he ▸ hw
    rw [choose]
    split
    · next g =>
        have pref : Prefer P 0 x z := by
          rcases g with g | ⟨g,f⟩
          · exact ⟨g.le,fun _ => by omega,fun he => (g.ne he).elim⟩
          · exact ⟨g.le,fun _ => by omega,fun _ _ => f⟩
        refine ⟨?_,?_⟩
        · intro w hw
          have := Option.some.inj hw
          subst w
          exact ⟨by simp,hx⟩
        · intro y hy hlen
          refine ⟨x,rfl,?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact Prefer.refl _ _ _
          · exact pref.trans (old y hy hlen)
    · next g =>
        have pref : Prefer P 0 z x :=
          ⟨le_of_not_gt fun h => g (.inl h),fun _ => by omega,
            fun he _ => le_of_not_gt fun f => g (.inr ⟨he.symm,f.le⟩)⟩
        refine ⟨?_,?_⟩
        · intro w hw
          have := Option.some.inj hw
          subst w
          exact ⟨List.mem_cons_of_mem _ hz,hzi⟩
        · intro y hy hlen
          refine ⟨z,rfl,?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact pref
          · exact old y hy hlen

theorem fill_correct (P : ℕ → ℝ) (n : ℕ) (xs : List Segment) :
    (fill P n xs).size = n+1 ∧ ∀ i, i ≤ n → Slot P xs i (fill P n xs)[i]?.join := by
  induction xs with
  | nil =>
    refine ⟨Array.size_replicate, ?_⟩
    intro i hi
    simp [fill,Slot,show i < n+1 by omega]
  | cons x xs ih =>
    rw [fill]
    refine ⟨Array.size_modify.trans ih.1,?_⟩
    intro i hi
    have old := ih.2 i hi
    rw [Array.getElem?_modify]
    split
    · next eq =>
        have hb : i < (fill P n xs).size := by omega
        rw [Array.getElem?_eq_getElem hb] at old ⊢
        exact old.add eq
    · next ne =>
        refine ⟨?_,?_⟩
        · intro y hy
          obtain ⟨h,h'⟩ := old.1 y hy
          exact ⟨List.mem_cons_of_mem _ h,h'⟩
        · intro y hy hl
          rcases List.mem_cons.mp hy with rfl | hy
          · contradiction
          · exact old.2 y hy hl

/-- Descending pass over the length-indexed array, skipping empty slots. -/
def collect (t : Table) : ℕ → List Segment
  | 0 => []
  | k+1 =>
    match t[k]?.join with
    | none => collect t k
    | some x => x :: collect t k

def Descending (xs : List Segment) : Prop :=
  xs.Pairwise (fun x y => len y < len x)

theorem collect_correct (P : ℕ → ℝ) (n : ℕ) (xs : List Segment) (k : ℕ) (hk : k ≤ n+1) :
    let ys := collect (fill P n xs) k
    ys.length ≤ k ∧ Descending ys ∧
      (∀ y ∈ ys, y ∈ xs ∧ len y < k) ∧
      ∀ y ∈ xs, len y < k → ∃ z ∈ ys, len z = len y ∧ Prefer P 0 z y := by
  induction k with
  | zero => simp [collect, Descending]
  | succ k ih =>
    obtain ⟨size,sorted,mem,cover⟩ := ih (by omega)
    have slot := (fill_correct P n xs).2 k (by omega)
    rw [collect]
    cases he : (fill P n xs)[k]?.join with
    | none =>
      refine ⟨size.trans (Nat.le_succ k),sorted,?_,?_⟩
      · intro y hy
        exact ⟨(mem _ hy).1,by have := (mem _ hy).2; omega⟩
      · intro y hy hlen
        by_cases h : len y = k
        · obtain ⟨_,h',_⟩ := slot.2 y hy h
          rw [he] at h'
          contradiction
        exact cover y hy (by omega)
    | some z =>
      obtain ⟨hz,hz'⟩ := slot.1 z he
      simp only [List.length_cons]
      refine ⟨by omega,List.pairwise_cons.mpr ⟨?_,sorted⟩,?_,?_⟩
      · intro y hy
        exact hz' ▸ (mem y hy).2
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨hz,by omega⟩
        · exact ⟨(mem _ hy).1,by have := (mem _ hy).2; omega⟩
      · intro y hy hlen
        by_cases h : len y = k
        · obtain ⟨w,hw,g⟩ := slot.2 y hy h
          rw [he] at hw
          have := Option.some.inj hw
          subst w
          exact ⟨z,by simp,hz'.trans h.symm,g⟩
        obtain ⟨w,hw,g⟩ := cover y hy (by omega)
        exact ⟨w,List.mem_cons_of_mem _ hw,g⟩

/-- Descending representatives. Slot 0 is empty because all nodes are nonempty. -/
def lines (P : ℕ → ℝ) (n : ℕ) :=
  collect (fill P n (candidates P n)) (n+1)

theorem Descending.length_le (h : Descending xs) (bound : ∀ x ∈ xs, 0 < len x ∧ len x ≤ n) :
    xs.length ≤ n := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨less,rest⟩ := List.pairwise_cons.mp h
    obtain ⟨pos,le⟩ := bound x (by simp)
    have ht := ih (n := n-1) rest (by
      intro y hy
      have := less y hy
      exact ⟨(bound _ (List.mem_cons_of_mem _ hy)).1,by omega⟩)
    rw [List.length_cons]
    omega

/-- All-offset reduction: a nonempty descending list of at most n legal lines
suffices; at each α it contains a global leader, not just a score surrogate. -/
theorem lines_correct (P : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    let ys := lines P n
    ys ≠ [] ∧ ys.length ≤ n ∧ Descending ys ∧
      (∀ y ∈ ys, Valid n y) ∧ ∀ α, ∃ y ∈ ys, Leader P α n y := by
  obtain ⟨_,_,_,valid,all⟩ := linear_candidates P n hn
  obtain ⟨_,sorted,mem,cover⟩ := collect_correct P n (candidates P n) (n+1) le_rfl
  have good : ∀ y ∈ lines P n, Valid n y := by
    rintro ⟨a,b⟩ hy
    exact valid a b (mem _ hy).1
  have lead (α : ℝ) : ∃ y ∈ lines P n, Leader P α n y := by
    obtain ⟨x,hx⟩ := exists_leader P α n hn
    have cand : x ∈ candidates P n := all α _ _ hx.shortest
    obtain ⟨y,hy,eq,pref⟩ := cover x cand (by have := hx.1.2; unfold len; omega)
    exact ⟨y,hy,good y hy,fun z hz => (pref.shift eq α).trans (hx.2 z hz)⟩
  refine ⟨?_,sorted.length_le ?_,sorted,good,lead⟩
  · intro h
    obtain ⟨_,hy,_⟩ := lead 0
    rw [h] at hy
    contradiction
  · intro x hx
    obtain ⟨h,h'⟩ := good x hx
    unfold len
    omega

end FormalResearch.Discrete.Offset
