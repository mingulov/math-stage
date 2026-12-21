import FormalResearch.Discrete.OffsetSources

/-!
# Reconstruct every augmented key from integer origin descriptions

During construction rows carry prices. The retained per-node code does not:
decoding needs only a path, slot data, and access to the origin's three local
catalogs and masks. The theorem covers the actual rows of the explicit tree,
not an assumption about a supplied ordering of origin slots.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Origins

variable {xs ys : List Row} {P : ℕ → ℝ} {h b : ℕ}

def annotated (P : ℕ → ℝ) (b : ℕ) : ℕ → List Row
  | 0 => rows (buildBlock P b (b+1)) [] []
  | h+1 => rows (buildBlock P b (b+2^(h+1))) (annotated P b h) (annotated P (b+2^h) h)

theorem projected (P : ℕ → ℝ) (b h : ℕ) :
    (annotated P b h).map Row.key = (build P b h).root.list := by
  induction h generalizing b with
  | zero => rw [annotated,rows_map]; rfl
  | succ h ih => rw [annotated,rows_map,ih,ih]; rfl

theorem ordering (P : ℕ → ℝ) (b h : ℕ) :
    Ordered (annotated P b h) ∧ LocalSlots (annotated P b h) ∧ Tight (annotated P b h) := by
  induction h generalizing b with
  | zero =>
    have e : Tight [] := by simp [Tight]
    exact ⟨rows_ordered _ .nil .nil,local_slots _ _ _,rows_tight _ e e⟩
  | succ h ih =>
    rw [annotated]
    exact ⟨rows_ordered _ (ih b).1 (ih (b+2^h)).1,local_slots _ _ _,
      rows_tight _ (ih b).2.2 (ih (b+2^h)).2.2⟩

def follow (t : Tree) : Path → View
  | [] => view t.root
  | side :: path =>
    match t with
    | .leaf c => view c
    | .fork _ L R => follow (if side then R else L) path

def Authentic (get : Path → View) (h : ℕ) (x : Row) :=
  localPrice (get x.path) x.slot = x.key.price ∧ x.slot * 2^x.path.length < 6*2^h

private theorem from_child {get sub : Path → View} {side : Bool} (h : ℕ)
    (link : ∀ path, get (side::path) = sub path)
    (ok : ∀ x ∈ xs, Authentic sub h x) :
    ∀ x ∈ up side xs, Authentic get (h+1) x := by
  intro a ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
  obtain ⟨price,size⟩ := ok _ ((pairs_sub xs).subset hy)
  simp only [Authentic,promote,link,price,List.length_cons,pow_succ]
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact ⟨trivial, Nat.mul_lt_mul_of_pos_right size (by decide)⟩

private theorem authentic_rows (get : Path → View) (h : ℕ) (v : BlockIndex)
    (here : get [] = view ⟨v,augment v (xs.map Row.key) (ys.map Row.key)⟩)
    (bound : (rows v xs ys).length ≤ 6*2^h)
    (lx : ∀ x ∈ up false xs, Authentic get h x)
    (ry : ∀ x ∈ up true ys, Authentic get h x) :
    ∀ x ∈ rows v xs ys, Authentic get h x := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  have pos : (augment v (xs.map Row.key) (ys.map Row.key))[i]? =
      some (rows v xs ys)[i].key := by
    rw [← rows_map,List.getElem?_map,List.getElem?_eq_getElem hi]
    rfl
  have a : i < (combineRows v xs ys).length := by simpa [rows] using hi
  have mem := List.getElem_mem a
  simp only [rows,List.getElem_mapIdx,number] at pos ⊢
  generalize he : (combineRows v xs ys)[i] = z at mem pos ⊢
  have lifted (side : Bool) (zs : List Row)
      (g : ∀ w ∈ up side zs, Authentic get h w) (hz : z ∈ up side zs) :
      Authentic get h {z with slot := if z.path = [] then i else z.slot} := by
    have ne : z.path ≠ [] := by
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      simp [promote]
    rw [if_neg ne]
    exact g z hz
  rcases List.mem_merge.mp mem with hm | hm
  · rcases List.mem_merge.mp hm with hm | hm
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
      have price := price_at pos (local_key hw).2
      simpa only [Authentic,here,if_true,List.length_nil,pow_zero,Nat.mul_one]
        using And.intro price (hi.trans_le bound)
    · exact lifted false xs lx hm
  · exact lifted true ys ry hm

theorem authentic (P : ℕ → ℝ) (b h : ℕ) :
    ∀ x ∈ annotated P b h, Authentic (follow (build P b h)) h x := by
  have bound : (annotated P b h).length ≤ 6*2^h := by
    have n := (stored_budget P h b 0).1
    rw [← projected,List.length_map] at n
    exact n
  induction h generalizing b with
  | zero =>
    rw [annotated] at bound ⊢
    exact authentic_rows _ _ _ rfl bound (by simp [up,takePairs]) (by simp [up,takePairs])
  | succ h ih =>
    rw [annotated] at bound ⊢
    have child (b : ℕ) : (annotated P b h).length ≤ 6*2^h := by
      have n := (stored_budget P h b 0).1
      rw [← projected,List.length_map] at n
      exact n
    refine authentic_rows _ _ _ ?_ bound ?_ ?_
    · rw [projected,projected]
      rfl
    · exact from_child h (fun _ => rfl) (ih b (child _))
    · exact from_child h (fun _ => rfl) (ih (b+2^h) (child _))

/-- The extra slot field fits the allocated three bits per path edge,
including the direct (deep) case. -/
theorem field_bound (P : ℕ → ℝ) (b h i : ℕ) (a : Row) (ha : a ∈ annotated P b h) :
    let d := a.path.length
    let f := Directory.field h (annotated P b h) i a
    f.u < 4^d ∧ f.z < 2^(3*d) ∧ (2*d ≤ h → f.z < 2^d) := by
  dsimp only [Directory.field]
  split
  · exact ⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide),fun _ => Nat.pow_pos (by decide)⟩
  split
  · next deep =>
    exact ⟨Nat.pow_pos (by decide),Slots.deep_slot _ _ _ deep (authentic P b h a ha).2,
      fun z => (deep.not_ge z).elim⟩
  · have m := Nat.mod_lt a.slot (Nat.pow_pos (a := 2) (n := a.path.length) (by decide))
    exact ⟨Directory.inside_bound _ _ _,m.trans_le (Nat.pow_le_pow_right (by decide)
      (by omega : a.path.length ≤ 3*a.path.length)),fun _ => m⟩

def decodeKey (h : ℕ) (get : Path → View) (code : Directory.Code)
    (i : ℕ) (f : Directory.Field) : Key :=
  let loc := Directory.locate h code i f
  ⟨localPrice (get loc.1) loc.2,f.path.length,(get []).tags[i]?.getD .pre⟩

def decode (h : ℕ) (get : Path → View) (code : Directory.Code) :=
  code.fields.mapIdx (decodeKey h get code)

private theorem field_path (h : ℕ) {xs : List Row} {i : ℕ} (hi : i < xs.length) :
    ((Directory.encode h xs).fields[i]'(by simp [Directory.encode,hi])).path = xs[i].path := by
  change ((xs.mapIdx (Directory.field h xs))[i]'(by simp [hi])).path = _
  rw [List.getElem_mapIdx]
  unfold Directory.field
  split_ifs <;> simp_all only

theorem decoded (P : ℕ → ℝ) (b h : ℕ) :
    decode h (follow (build P b h)) (Directory.encode h (annotated P b h)) =
      (build P b h).root.list := by
  have tags : (follow (build P b h) []).tags =
      ((annotated P b h).map Row.key).map Key.src := by rw [projected]; rfl
  rw [← projected]
  unfold decode
  apply List.ext_getElem
  · simp [Directory.encode]
  intro i hi hj
  have pos : i < (annotated P b h).length := by simpa using hj
  obtain ⟨order,slots,tight⟩ := ordering P b h
  have found := Directory.locate_correct h order slots i pos
  have price := (authentic P b h _ (List.getElem_mem pos)).1
  have depth := tight _ (List.getElem_mem pos)
  rw [List.getElem_mapIdx,decodeKey,found,tags,List.getElem?_map,List.getElem?_map,
    List.getElem?_eq_getElem pos,List.getElem_map]
  rw [field_path h pos,depth,price]
  rfl

end FormalResearch.Discrete.Offset.Search.Origins
