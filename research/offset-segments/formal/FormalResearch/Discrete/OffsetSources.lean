import FormalResearch.Discrete.OffsetOrigins

/-!
# Recover a local price at an augmented slot

A source projection of a stable merge is the original local list. This needs
more than equality of multisets: the ordinal within the source is recovered
by rank even at ties. The view here retains ordinary local indexes and the
source labels, but no prices from descendants.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Origins

variable {xs ys : List Key} {s : Source} {v : BlockIndex} {p : ℕ}

def labels (s : Source) (xs : List Key) := xs.filter (fun x => decide (x.src = s))

private theorem merge_left (s : Source) (h : ∀ a ∈ ys, a.src ≠ s) (xs : List Key) :
    labels s (merge xs ys) = labels s xs := by
  unfold merge labels
  induction xs,ys using List.merge.induct before with
  | case1 ys =>
    rw [List.merge]
    exact List.filter_eq_nil_iff.mpr (fun x hx => by simp [h x hx])
  | case2 xs _ => simp
  | case3 a t b u le ih =>
    rw [List.merge,if_pos le,List.filter_cons,List.filter_cons,ih h]
  | case4 a t b u gt ih =>
    rw [List.merge,if_neg gt,List.filter_cons_of_neg (by simp [h b List.mem_cons_self])]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem merge_right (s : Source) (h : ∀ a ∈ xs, a.src ≠ s) (ys : List Key) :
    labels s (merge xs ys) = labels s ys := by
  unfold merge labels
  induction xs,ys using List.merge.induct before with
  | case1 ys => simp
  | case2 xs _ =>
    rw [show xs.merge [] before = xs by simp]
    exact List.filter_eq_nil_iff.mpr (fun x hx => by simp [h x hx])
  | case3 a t b u le ih =>
    rw [List.merge,if_pos le,List.filter_cons_of_neg (by simp [h a List.mem_cons_self])]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
  | case4 a t b u gt ih =>
    rw [List.merge,if_neg gt,List.filter_cons,List.filter_cons,ih h]

private theorem label_keys (s : Source) (v : Index) : labels s (keys s v) = keys s v :=
  List.filter_eq_self.mpr fun _ h => decide_eq_true (key_zero h).2

def localType (s : Source) := s = .pre ∨ s = .suf ∨ s = .opt

def atType (v : BlockIndex) (s : Source) : Index :=
  match s with
  | .pre => v.pre
  | .suf => v.suf
  | _ => v.opt

theorem projection (v : BlockIndex) (xs ys : List Key) (h : localType s) :
    labels s (augment v xs ys) = keys s (atType v s) := by
  have none (t : Source) (ne : t ≠ s) (x : List Key) :
      ∀ a ∈ sample t x, a.src ≠ s := by
    intro a ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    exact ne
  have absent {t : Source} (ne : t ≠ s) (x : Index) :
      ∀ a ∈ keys t x, a.src ≠ s :=
    fun a ha eq => ne ((key_zero ha).2.symm.trans eq)
  unfold augment localList
  have hr : Source.right ≠ s := by rcases h with rfl | rfl | rfl <;> decide
  have hl : Source.left ≠ s := by rcases h with rfl | rfl | rfl <;> decide
  rw [merge_left s (none _ hr _),merge_left s (none _ hl _)]
  rcases h with rfl | rfl | rfl
  · rw [merge_left _ (absent (by decide : Source.opt ≠ .pre) _),
      merge_left _ (absent (by decide : Source.suf ≠ .pre) _),label_keys]
    rfl
  · rw [merge_left _ (absent (by decide : Source.opt ≠ .suf) _),
      merge_right _ (absent (by decide : Source.pre ≠ .suf) _),label_keys]
    rfl
  · have no : ∀ a ∈ merge (keys .pre v.pre) (keys .suf v.suf), a.src ≠ .opt := by
      intro a ha
      rcases List.mem_merge.mp ha with e | e
      · exact absent (by decide : Source.pre ≠ .opt) _ _ e
      · exact absent (by decide : Source.suf ≠ .opt) _ _ e
    rw [merge_right _ no,label_keys]
    rfl

theorem at_rank (s : Source) (xs : List Key) {x : Key}
    (loc : xs[p]? = some x) (tag : x.src = s) :
    (labels s xs)[rank s xs p]? = some x := by
  obtain ⟨hp,rfl⟩ := List.getElem?_eq_some_iff.mp loc
  have eq := congrArg (labels s) (List.take_append_drop p xs)
  unfold labels at eq
  rw [List.filter_append,List.drop_eq_getElem_cons hp,
    List.filter_cons_of_pos (p := fun x : Key => decide (x.src = s)) (a := xs[p]) (decide_eq_true tag)] at eq
  unfold rank labels
  rw [← List.map_take,List.filter_map,List.length_map,← eq]
  simp only [Function.comp_def,id_eq]
  rw [List.getElem?_append_right (le_refl _),Nat.sub_self,List.getElem?_cons_zero]

/-- At this stage only the nonlocal prices have been removed. -/
structure View where
  localIndex : BlockIndex
  tags : List Source

def view (c : Cell) : View := ⟨c.localIndex,c.list.map Key.src⟩

def localPrice (v : View) (p : ℕ) : Option ℝ :=
  let s := v.tags[p]?.getD .pre
  let i := (((v.tags.map (fun x => decide (x = s))).take p).filter id).length
  ((keys s (atType v.localIndex s))[i]?).bind Key.price

theorem price_at {x : Key} (loc : (augment v xs ys)[p]? = some x)
    (tag : localType x.src) :
    localPrice (view ⟨v,augment v xs ys⟩) p = x.price := by
  have k := at_rank _ _ loc (rfl : x.src = x.src)
  rw [projection _ _ _ tag] at k
  dsimp only [localPrice,view]
  rw [List.getElem?_map,loc,List.map_map]
  change ((keys x.src (atType v x.src))[rank x.src (augment v xs ys) p]?).bind Key.price = _
  rw [k]
  rfl

end FormalResearch.Discrete.Offset.Search.Origins
