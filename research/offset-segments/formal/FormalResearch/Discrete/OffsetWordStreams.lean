import FormalResearch.Discrete.OffsetWordTape

/-!
# Two selects and a bounded window on both kinds of variable field

Local routes have length at most h. Each key originates at a descendant,
so its complete field uses at most 4h bits. The chosen stride is large
enough for one unaligned window, including widths zero and 4h.
-/
noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Words

open Local Slots
variable {b : ℕ}

structure Fields (b : ℕ) where
  data : Tape b
  marks : Tape b

def fields (b : ℕ) (u : Stream.Code) : Fields b := ⟨pack b u.data,pack b u.marks⟩

def Fields.read (u : Fields b) (i : ℕ) : Path :=
  let s := u.marks.sel i - i
  let t := u.marks.sel (i+1) - (i+1)
  u.data.data.window s (t-s)

def Fields.get (u : Fields b) (i : ℕ) : Option Path :=
  if i < u.marks.count - 1 then some (u.read i) else none

private theorem delimiter_span (xs : List Path) (i : ℕ) (hi : i < xs.length) :
    let m := (Stream.pack xs).marks
    select (i+1) m - (i+1) - (select i m - i) = xs[i].length := by
  let a := xs.take i
  let t := xs.drop (i+1)
  have size : a.length = i := by simp [a,hi.le]
  have split : a ++ xs[i] :: t = xs := by
    rw [←List.drop_eq_getElem_cons hi]
    exact List.take_append_drop _ _
  have x := Stream.boundary a (xs[i]::t)
  have y := Stream.boundary (a++[xs[i]]) t
  rw [size,split] at x
  simp only [List.length_append,List.length_singleton,size,List.append_assoc,
    List.singleton_append,split,List.flatten_append,List.flatten_singleton] at y
  dsimp only [Stream.pack]
  omega

theorem read_field (hb : 0 < b) (xs : List Path)
    (fit : ∀ p ∈ xs, p.length ≤ block b) (i : ℕ) (hi : i < xs.length) :
    (fields b (Stream.pack xs)).read i = Stream.atIndex (Stream.pack xs) i := by
  have bound := fit _ (List.getElem_mem hi)
  rw [←delimiter_span xs i hi] at bound
  simp only [Fields.read,fields,select_correct hb]
  exact window_correct (block_pos hb) _ _ _ bound

theorem get_field (hb : 0 < b) (xs : List Path)
    (fit : ∀ p ∈ xs, p.length ≤ block b) (i : ℕ) :
    (fields b (Stream.pack xs)).get i =
      if i < Wire.streamLength (Stream.pack xs) then some (Stream.atIndex (Stream.pack xs) i)
      else none := by
  have len : (fields b (Stream.pack xs)).marks.count - 1 =
      Wire.streamLength (Stream.pack xs) := rfl
  rw [Fields.get,len,Wire.stream_length]
  split
  · next hi => rw [read_field hb _ fit _ hi]
  · rfl

theorem routes_short (P : ℕ → ℝ) (a h : ℕ) (scale : 4*h ≤ block b) :
    ∀ p ∈ (Local.encode P a h).paths, p.length ≤ block b := by
  have bound (z : Segment) : ∀ a h, (route a z h).length ≤ h := by
    intro a h
    induction h generalizing a with
    | zero => rfl
    | succ h ih =>
      rw [route]
      split_ifs <;> simp [ih]
  intro p hp
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
  exact (bound _ _ _).trans (by omega)

theorem depth_le (P : ℕ → ℝ) (a h : ℕ) :
    ∀ x ∈ (build P a h).root.list, x.depth ≤ h := by
  induction h generalizing a with
  | zero =>
    intro x hx
    simp only [build,Tree.root,makeCell,augment,sample,chosen,List.map_nil,merge,
      List.mem_merge,List.not_mem_nil,or_false] at hx
    exact (Origins.local_key hx).1.le
  | succ h ih =>
    intro x hx
    have lifted (a : ℕ) (s : Source) (mem : x ∈ sample s (build P a h).root.list) :
        x.depth ≤ h+1 := by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
      exact Nat.succ_le_succ (ih a y ((chosen_sub _).subset hy))
    simp only [build,Tree.root,makeCell,augment,merge,List.mem_merge] at hx
    rcases hx with (loc | l) | r
    · exact (Origins.local_key loc).1.le.trans (Nat.zero_le _)
    · exact lifted _ _ l
    · exact lifted _ _ r

theorem fields_short (P : ℕ → ℝ) (a h : ℕ) (scale : 4*h ≤ block b) :
    ∀ p ∈ (Directory.encode h (Origins.annotated P a h)).fields.map (Stream.encodeField h),
      p.length ≤ block b := by
  intro p hp
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
  have mem := List.mem_map_of_mem (f:=fun z : Directory.Field => z.path.length) hf
  rw [Storage.field_depths] at mem
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
  rw [Stream.width,← eq]
  exact (Nat.mul_le_mul_left 4 (depth_le P a h _ hx)).trans scale

end FormalResearch.Discrete.Offset.Search.Words
