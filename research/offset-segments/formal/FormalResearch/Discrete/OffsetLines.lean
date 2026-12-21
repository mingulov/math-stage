import FormalResearch.Discrete.OffsetLengths

/-!
# An interval sequence determines the activation keys

Each record of a well-formed envelope wins at some price, and conversely.
The intervals occur in decreasing length order. Adjacent pairs and the
prefix function suffice to reconstruct the entire Index, including its
reverse-order array. These facts apply independently to the three types.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Local

variable {P : ℕ → ℝ} {q : Stair} {l r : ℕ} {a : Segment}

def entries (v : Index) : List Segment :=
  v.initial :: v.changes.toList.reverse.map Prod.snd

theorem entry_step (q : Stair) (s : Segment) (t : ℝ) :
    entries (q.step s t).pack = entries q.pack ++ [s] := by
  simp [entries,Stair.changes,Stair.pack,Stair.initial]

private theorem initial_before (q : Stair) (t : ℝ) :
    ∃ α < t, q.winner α = q.initial := by
  induction q generalizing t with
  | base => exact ⟨t-1,sub_lt_self _ zero_lt_one,rfl⟩
  | step q x k ih =>
    obtain ⟨α,lt,hit⟩ := ih (min k t)
    have le := lt_of_lt_of_le lt (min_le_left _ _)
    exact ⟨α,lt_of_lt_of_le lt (min_le_right _ _),
      by rw [Stair.winner,if_neg le.not_ge,hit,Stair.initial]⟩

theorem attained {v : Index} (h : Good v) (mem : a ∈ entries v) :
    ∃ α, v.query α = a := by
  obtain ⟨Q,q,well,rfl⟩ := h
  rcases List.mem_cons.mp mem with rfl | m
  · obtain ⟨α,_,hit⟩ := initial_before q 0
    exact ⟨α,by rw [well.query_eq]; exact hit⟩
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
  have he' : e ∈ q.changes := by simpa [Stair.pack] using he
  exact ⟨e.1,by rw [well.query_eq]; exact (well.genuine e he').1⟩

theorem present {v : Index} (h : Good v) (α : ℝ) :
    v.query α ∈ entries v := by
  obtain ⟨Q,q,well,rfl⟩ := h
  rw [well.query_eq]
  induction q with
  | base x => simp [Stair.winner,entries,Stair.pack,Stair.initial]
  | step q s t ih =>
    rw [entry_step,Stair.winner]
    cases well with
    | step prior _ _ =>
      split
      · simp
      · exact List.mem_append_left _ (ih prior)

theorem decreasing {v : Index} (h : Good v) : Descending (entries v) := by
  obtain ⟨Q,q,well,rfl⟩ := h
  induction well with
  | base => simp [entries,Stair.pack,Stair.changes,Descending]
  | @step q x w short later ih =>
    rw [entry_step,Descending,List.pairwise_append]
    refine ⟨ih,by simp,?_⟩
    intro a ha b hb
    have eq := List.mem_singleton.mp hb
    obtain ⟨α,win⟩ := attained (v := q.pack) ⟨Q,q,w,rfl⟩ ha
    rw [w.query_eq] at win
    rw [eq,← win]
    exact short.trans_le (w.winner_bound α).2

/-- Input is in increasing length order (reverse the decoded sequence).
The empty case is unreachable on a nonempty catalog. -/
def fromShort (P : ℕ → ℝ) : List Segment → Index
  | [] => ⟨(0,0),#[]⟩
  | [x] => ⟨x,#[]⟩
  | x::y::t =>
    let k := fromShort P (y::t)
    ⟨k.initial,((cross P y x,x) :: k.changes.toList).toArray⟩

def restore (P : ℕ → ℝ) (xs : List Segment) := fromShort P xs.reverse

private theorem top_head (q : Stair) :
    (entries q.pack).reverse.head? = some q.top := by
  cases q with
  | base => rfl
  | step p s t => simp [entry_step,Stair.top]

theorem restore_correct (h : Well P q) : restore P (entries q.pack) = q.pack := by
  induction h with
  | base => rfl
  | @step q x w short later ih =>
    rw [restore,entry_step,List.reverse_append]
    have head := top_head q
    unfold restore at ih
    cases e : (entries q.pack).reverse with
    | nil => rw [e] at head; contradiction
    | cons a t =>
      rw [e] at head ih
      have ha := Option.some.inj head
      subst a
      rw [List.reverse_singleton,List.singleton_append,fromShort,ih]
      simp [Stair.pack,Stair.initial,Stair.changes]

theorem good_anchored (P : ℕ → ℝ) (s : Bool) (h : l < r) :
    ∃ q, Well P q ∧ anchoredIndex P l r s = q.pack := by
  have ne : anchored l r s (r-l) ≠ [] := by
    intro eq
    have mem : (l,r) ∈ anchored l r s (r-l) := by
      rw [anchored_mem s le_rfl]
      simp [len,h]
    rw [eq] at mem
    contradiction
  exact ⟨_,(envelope_correct P _ ne (anchored_sorted _ le_rfl)).1,rfl⟩

def edgeMask (m : ℕ) (v : Index) := bits m ((entries v).map len)

def anchoredDecode (P : ℕ → ℝ) (l r : ℕ) (s : Bool) (mask : List Bool) :=
  restore P ((widths (r-l) mask).map fun k => if s then (l,l+k) else (r-k,r))

theorem anchored_intervals (P : ℕ → ℝ) (s : Bool) (h : l < r) :
    let v := anchoredIndex P l r s
    ((widths (r-l) (edgeMask (r-l) v)).map (fun k => if s then (l,l+k) else (r-k,r))) =
      entries v := by
  intro v
  obtain ⟨q,well,eq⟩ := good_anchored P s h
  have good : Good v := ⟨P,q,well,eq⟩
  have all (x : Segment) (hx : x ∈ entries v) :
      l ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ r ∧ (if s then x.1 = l else x.2 = r) := by
    obtain ⟨α,win⟩ := attained good hx
    have z := anchoredIndex_correct P α s h
    change (anchoredIndex P l r s).query α = x at win
    dsimp only at z
    rw [win] at z
    cases s
    · exact ⟨z.2.1,z.2.2.1,z.1.le,z.1⟩
    · exact ⟨z.1.ge,z.2.1.1,z.2.1.2,z.1⟩
  have bound : Bounded (r-l) ((entries v).map len) := by
    rw [Bounded,List.pairwise_map,List.forall_mem_map]
    refine ⟨decreasing good,?_⟩
    intro x hx
    have := all x hx
    unfold len
    omega
  rw [edgeMask,bit_widths bound,List.map_map]
  have same := List.map_congr_left (l := entries v)
    (f := (fun k => if s then (l,l+k) else (r-k,r)) ∘ len) (g := id) (by
      intro x hx
      have := all x hx
      cases s <;> simp [len,Prod.ext_iff] at this ⊢ <;> omega)
  rw [same,List.map_id]

theorem anchored_decode (P : ℕ → ℝ) (s : Bool) (h : l < r) :
    let v := anchoredIndex P l r s
    anchoredDecode P l r s (edgeMask (r-l) v) = v := by
  obtain ⟨q,well,eq⟩ := good_anchored P s h
  dsimp only [anchoredDecode]
  rw [anchored_intervals P s h,eq,restore_correct well]

end FormalResearch.Discrete.Offset.Search.Local
