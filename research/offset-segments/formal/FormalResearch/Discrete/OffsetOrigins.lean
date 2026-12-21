import FormalResearch.Discrete.OffsetDirectory

/-!
# Where does each promoted item come from?

Construction attaches a temporary (path,slot) pair to each key. The slot is
initialized *after* the merge of the origin's own five inputs, not in the local
list of one type. Annotations are copied forward only by the actual chosen
subsequence. We prove that projecting away the annotations gives exactly the
explicit cascade, and that slots from any one origin form an increasing list.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Origins

def childSource (side : Bool) : Source := if side then .right else .left

def promote (side : Bool) (x : Row) : Row :=
  ⟨⟨x.key.price,x.key.depth+1,childSource side⟩,side::x.path,x.slot⟩

def takePairs : List Row → List Row
  | [] => []
  | [_] => []
  | a::b::t => (if a.key.depth ≤ b.key.depth then a else b) :: takePairs t

def up (side : Bool) (xs : List Row) := (takePairs xs).map (promote side)

def locals (v : BlockIndex) := (localList v).map fun x => Row.mk x [] 0

def leq (a b : Row) := before a.key b.key

def combineRows (v : BlockIndex) (xs ys : List Row) :=
  ((locals v).merge (up false xs) leq).merge (up true ys) leq

def number (i : ℕ) (x : Row) : Row :=
  {x with slot := if x.path = [] then i else x.slot}

def rows (v : BlockIndex) (xs ys : List Row) :=
  (combineRows v xs ys).mapIdx number

theorem pairs_sub (xs : List Row) : (takePairs xs).Sublist xs := by
  induction xs using takePairs.induct with
  | case1 => simp [takePairs]
  | case2 => simp [takePairs]
  | case3 a b t ih =>
    rw [takePairs]
    split
    · exact (ih.cons b).cons_cons a
    · exact (ih.cons_cons b).cons a

theorem pairs_map (xs : List Row) :
    (takePairs xs).map Row.key = chosen (xs.map Row.key) := by
  induction xs using takePairs.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b t ih =>
    simp only [takePairs,List.map_cons,chosen,ih]
    split <;> rfl

theorem up_map (side : Bool) (xs : List Row) :
    (up side xs).map Row.key = sample (childSource side) (xs.map Row.key) := by
  rw [up,sample,← pairs_map,List.map_map,List.map_map]
  rfl

theorem rows_map (v : BlockIndex) (xs ys : List Row) :
    (rows v xs ys).map Row.key = augment v (xs.map Row.key) (ys.map Row.key) := by
  have E (zs : List Row) : (zs.mapIdx number).map Row.key = zs.map Row.key := by
    apply List.ext_getElem
    · simp
    intro i h k
    simp only [List.getElem_map,List.getElem_mapIdx,number]
  have M (x y : List Row) :
      (x.merge y leq).map Row.key = merge (x.map Row.key) (y.map Row.key) :=
    List.map_merge (fun _ _ _ _ => rfl)
  rw [rows,E,combineRows,M,M,up_map,up_map]
  simp [locals,Function.comp_def,augment,childSource]

theorem local_slots (v : BlockIndex) (xs ys : List Row) :
    LocalSlots (rows v xs ys) := by
  intro i hi
  simp only [rows,List.getElem_mapIdx,number]
  intro eq
  exact if_pos eq

def Old (a b : Row) :=
  a.path ≠ [] → a.path = b.path → a.slot < b.slot

private theorem join_old {xs ys : List Row} (x : xs.Pairwise Old) (y : ys.Pairwise Old)
    (diff : ∀ a ∈ xs, ∀ b ∈ ys, a.path ≠ b.path) :
    (xs.merge ys leq).Pairwise Old := by
  induction xs,ys using List.merge.induct leq with
  | case1 ys => simpa using y
  | case2 xs _ => simpa using x
  | case3 a t b u le ih =>
    rw [List.merge,if_pos le]
    have tail := ih (List.pairwise_cons.mp x).2 y
      (fun z hz => diff z (List.mem_cons_of_mem _ hz))
    refine List.pairwise_cons.mpr ⟨?_,tail⟩
    intro w hw
    rcases List.mem_merge.mp hw with hx | hy
    · exact (List.pairwise_cons.mp x).1 _ hx
    · exact fun _ h => (diff a List.mem_cons_self w hy h).elim
  | case4 a t b u gt ih =>
    rw [List.merge,if_neg gt]
    have tail := ih x (List.pairwise_cons.mp y).2
      (fun z hz w hw => diff z hz w (List.mem_cons_of_mem _ hw))
    refine List.pairwise_cons.mpr ⟨?_,tail⟩
    intro w hw
    rcases List.mem_merge.mp hw with hx | hy
    · exact fun _ h => (diff w hx b List.mem_cons_self h.symm).elim
    · exact (List.pairwise_cons.mp y).1 _ hy

private theorem up_old {xs : List Row} (h : Ordered xs) (side : Bool) :
    (up side xs).Pairwise Old := by
  rw [up,List.pairwise_map]
  have p := List.Pairwise.sublist (pairs_sub xs) h
  apply List.Pairwise.imp _ p
  intro a b prior _ eq
  exact prior (List.cons.inj eq).2

private theorem old_local (v : BlockIndex) : (locals v).Pairwise Old := by
  rw [locals,List.pairwise_map,List.pairwise_iff_getElem]
  exact fun _ _ _ _ _ ne => (ne rfl).elim

theorem rows_ordered {xs ys : List Row} (v : BlockIndex) (x : Ordered xs) (y : Ordered ys) :
    Ordered (rows v xs ys) := by
  have l := join_old (old_local v) (up_old x false) (by
    intro a ha b hb
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
    simp [promote])
  have all : (combineRows v xs ys).Pairwise Old :=
    join_old l (up_old y true) (by
      intro a ha b hb
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
      rcases List.mem_merge.mp ha with h | h <;>
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp h <;> simp [promote])
  rw [Ordered,rows,List.pairwise_iff_getElem]
  intro i j hi hj lt eq
  simp only [List.length_mapIdx] at hi hj
  have prior := List.pairwise_iff_getElem.mp all i j hi hj lt
  simp only [List.getElem_mapIdx,number] at eq ⊢
  by_cases root : (combineRows v xs ys)[i].path = []
  · rw [if_pos root,if_pos (eq.symm.trans root)]
    exact lt
  rw [if_neg root,if_neg (fun h => root (eq.trans h))]
  exact prior root eq

theorem key_zero {s : Source} {v : Index} {a : Key} (ha : a ∈ keys s v) :
    a.depth = 0 ∧ a.src = s := by
  rcases List.mem_cons.mp ha with rfl | m
  · exact ⟨rfl,rfl⟩
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
  exact ⟨rfl,rfl⟩

theorem local_key {v : BlockIndex} {a : Key} (ha : a ∈ localList v) :
    a.depth = 0 ∧ (a.src = .pre ∨ a.src = .suf ∨ a.src = .opt) := by
  rcases List.mem_merge.mp ha with h | h
  · rcases List.mem_merge.mp h with h | h
    · exact ⟨(key_zero h).1,.inl (key_zero h).2⟩
    · exact ⟨(key_zero h).1,.inr (.inl (key_zero h).2)⟩
  · exact ⟨(key_zero h).1,.inr (.inr (key_zero h).2)⟩

def Tight (xs : List Row) := ∀ x ∈ xs, x.path.length = x.key.depth

theorem rows_tight {xs ys : List Row} (v : BlockIndex) (x : Tight xs) (y : Tight ys) :
    Tight (rows v xs ys) := by
  have inherit {zs : List Row} (side : Bool) (h : Tight zs) : Tight (up side zs) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    simp [promote,h b ((pairs_sub zs).subset hb)]
  have ok : Tight (combineRows v xs ys) := by
    intro a ha
    rcases List.mem_merge.mp ha with ha | ha
    · rcases List.mem_merge.mp ha with ha | ha
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
        exact (local_key hb).1.symm
      · exact inherit _ x a ha
    · exact inherit _ y a ha
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  simp only [rows,List.length_mapIdx] at hi
  simp only [rows,List.getElem_mapIdx,number]
  exact ok _ (List.getElem_mem hi)

end FormalResearch.Discrete.Offset.Search.Origins
