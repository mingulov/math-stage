import FormalResearch.Discrete.OffsetSearch

/-!
# Five-way merging and source ranks

The active local ordinal and the number of promoted elements seen in each
child are ranks in five masks. The operations here use explicit prices;
the physical packing and its cost are separate mathematical arguments.
A stable merge by price is sufficient, since searches pass whole tie groups.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search

variable {xs ys : List Key} {q : Stair} {P : ℕ → ℝ} {l r : ℕ}

def before (a b : Key) : Bool :=
  match a.price,b.price with
  | none, _ => true
  | _, none => false
  | some x, some y => decide (x ≤ y)

private theorem before_iff (a b : Key) :
    before a b = true ↔ ∀ α, passed α b = true → passed α a = true := by
  unfold before passed
  cases a.price with
  | none => simp
  | some x =>
    cases b.price with
    | none =>
      simp only [Bool.false_eq_true, false_iff, decide_eq_true_eq]
      exact fun h => (sub_lt_self x zero_lt_one).not_ge (h (x-1) trivial)
    | some y =>
      simp only [decide_eq_true_eq]
      exact ⟨fun h _ hy => h.trans hy,fun h => h y le_rfl⟩

private theorem trans (a b c : Key) (x : before a b = true) (y : before b c = true) :
    before a c = true := by
  rw [before_iff] at x y ⊢
  exact fun α h => x α (y α h)

private theorem totalKeys (a b : Key) : (before a b || before b a) = true := by
  unfold before
  cases a.price <;> cases b.price <;> simp [le_total]

def merge (xs ys : List Key) := xs.merge ys before

theorem mono_merge (x : Mono xs) (y : Mono ys) : Mono (merge xs ys) := by
  apply List.Pairwise.imp (fun {a b} h => (before_iff a b).mp h)
  exact List.pairwise_merge trans totalKeys xs ys
    (x.imp (fun {a b} h => (before_iff a b).mpr h))
    (y.imp (fun {a b} h => (before_iff a b).mpr h))

theorem chosen_sub (xs : List Key) : (chosen xs).Sublist xs := by
  induction xs using chosen.induct with
  | case1 => simp [chosen]
  | case2 => simp [chosen]
  | case3 a b t ih =>
    rw [chosen]
    split
    · exact (ih.cons b).cons_cons a
    · exact (ih.cons_cons b).cons a

def sample (s : Source) (xs : List Key) :=
  (chosen xs).map fun x => Key.mk x.price (x.depth+1) s

theorem mono_sample (s : Source) (h : Mono xs) : Mono (sample s xs) := by
  unfold Mono sample
  rw [List.pairwise_map]
  exact List.Pairwise.sublist (chosen_sub xs) h

/-- All sentinels occur, even when they have equal price. Changes are
reversed to match the low-to-high order in the augmented catalog. -/
def keys (s : Source) (v : Index) : List Key :=
  ⟨none,0,s⟩ :: v.changes.toList.reverse.map fun e => ⟨some e.1,0,s⟩

def Good (v : Index) := ∃ Q q, Well Q q ∧ v = q.pack

theorem mono_local (s : Source) {v : Index} (h : Good v) : Mono (keys s v) := by
  obtain ⟨Q,q,well,rfl⟩ := h
  unfold Mono keys
  rw [List.pairwise_cons, List.pairwise_map,List.pairwise_reverse]
  refine ⟨fun _ _ _ _ => rfl,?_⟩
  have eq : q.pack.changes.toList = q.changes := by simp [Stair.pack]
  rw [eq]
  refine well.ordered.1.imp ?_
  intro a b lt α
  simp only [passed,decide_eq_true_eq]
  exact lt.le.trans

private theorem count_position (h : Well P q) (α : ℝ) :
    (q.changes.filter (fun e => decide (e.1 ≤ α))).length + q.position α =
      q.changes.length := by
  induction h with
  | base => simp [Stair.changes,Stair.position]
  | @step prev x h _ later ih =>
    simp only [Stair.changes, Stair.position]
    by_cases good : cross P prev.top x ≤ α
    · have all : prev.changes.filter (fun e => decide (e.1 ≤ α)) = prev.changes := by
        apply List.filter_eq_self.mpr
        exact fun e he => decide_eq_true ((h.ordered.2 _ later e he).le.trans good)
      simp [good,all]
    · simp [good,← Nat.add_assoc,ih]

/-- Rank k counts the sentinel. The underlying Index uses decreasing keys. -/
def read (v : Index) (k : ℕ) :=
  (v.changes[v.changes.size+1-k]?.map Prod.snd).getD v.initial

theorem read_hits (s : Source) {v : Index} (h : Good v) (α : ℝ) :
    read v (hits α (keys s v)) = v.query α := by
  obtain ⟨Q,q,well,rfl⟩ := h
  have eq : hits α (keys s q.pack) + q.position α = q.pack.changes.size + 1 := by
    have := count_position well α
    rw [keys,hits_cons]
    simp [hits,Stair.pack,passed,List.filter_map,Function.comp_def,List.filter_reverse]
    omega
  unfold read
  rw [show q.pack.changes.size+1-hits α (keys s q.pack) = q.position α by omega]
  rw [well.query_eq]
  simpa only [Stair.pack,List.getElem?_toArray] using (q.position_spec α).2

def localList (v : BlockIndex) :=
  merge (merge (keys .pre v.pre) (keys .suf v.suf)) (keys .opt v.opt)

def augment (v : BlockIndex) (xs ys : List Key) :=
  merge (merge (localList v) (sample .left xs)) (sample .right ys)

def Sound (v : BlockIndex) := Good v.pre ∧ Good v.suf ∧ Good v.opt

theorem sound_block (P : ℕ → ℝ) (hlr : l < r) : Sound (buildBlock P l r) := by
  have edge (s : Bool) : Good (anchoredIndex P l r s) := by
    have ne : anchored l r s (r-l) ≠ [] := by
      intro eq
      have mem : (l,r) ∈ anchored l r s (r-l) := by
        rw [anchored_mem s le_rfl]
        simp [len,hlr]
      rw [eq] at mem
      contradiction
    exact ⟨_,_,(envelope_correct P _ ne (anchored_sorted _ le_rfl)).1,rfl⟩
  let Q := fun i => P (i+l)
  exact ⟨edge true,edge false,_,_,(all_offsets_envelope Q (r-l) (by omega)).1,rfl⟩

theorem mono_augment {v : BlockIndex} (h : Sound v) (x : Mono xs) (y : Mono ys) :
    Mono (augment v xs ys) :=
  mono_merge (mono_merge (mono_merge
    (mono_merge (mono_local _ h.1) (mono_local _ h.2.1)) (mono_local _ h.2.2))
    (mono_sample _ x)) (mono_sample _ y)

/-- Rank counts true bits at positions strictly smaller than k. -/
def rank (s : Source) (xs : List Key) (k : ℕ) :=
  (((xs.map (fun x => decide (x.src = s))).take k).filter id).length

def count (s : Source) (α : ℝ) (xs : List Key) :=
  ((xs.filter (passed α)).filter (fun x => decide (x.src = s))).length

theorem rank_hits (s : Source) (α : ℝ) (h : Mono xs) :
    rank s xs (hits α xs) = count s α xs := by
  unfold rank count
  rw [← List.map_take, take_hits h, List.filter_map,List.length_map]
  rfl

theorem count_merge (s : Source) (α : ℝ) (xs ys : List Key) :
    count s α (merge xs ys) = count s α xs + count s α ys := by
  have p := List.merge_perm_append (xs := xs) (ys := ys) before
  have q := (p.filter (passed α)).filter (fun x => decide (x.src = s))
  unfold count merge
  rw [q.length_eq]
  simp

theorem count_source (s t : Source) (α : ℝ) (h : ∀ x ∈ xs, x.src = t) :
    count s α xs = if t = s then hits α xs else 0 := by
  unfold count hits
  split
  · next eq =>
    rw [List.filter_eq_self.mpr]
    intro x hx
    exact decide_eq_true ((h x (List.mem_filter.mp hx).1).trans eq)
  · next ne =>
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    intro x hx
    simp [h x (List.mem_filter.mp hx).1,ne]

theorem count_local (s t : Source) (α : ℝ) (v : Index) :
    count s α (keys t v) = if t = s then hits α (keys t v) else 0 := by
  apply count_source
  simp only [keys,List.forall_mem_cons,List.forall_mem_map]
  exact ⟨trivial,fun _ _ => trivial⟩

theorem count_sample (s t : Source) (α : ℝ) (xs : List Key) :
    count s α (sample t xs) = if t = s then hits α (chosen xs) else 0 := by
  rw [count_source s t α (by simp [sample])]
  simp [sample,hits,List.filter_map,Function.comp_def]
  rfl

/-- One rank per source suffices, even at multiway price ties. -/
theorem rank_augment (s : Source) (α : ℝ) {v : BlockIndex}
    (h : Mono (augment v xs ys)) :
    rank s (augment v xs ys) (hits α (augment v xs ys)) =
      match s with
      | .pre => hits α (keys .pre v.pre)
      | .suf => hits α (keys .suf v.suf)
      | .opt => hits α (keys .opt v.opt)
      | .left => hits α (chosen xs)
      | .right => hits α (chosen ys) := by
  rw [rank_hits s α h]
  cases s <;> simp [augment,localList,count_merge,count_local,count_sample]

end FormalResearch.Discrete.Offset.Search
