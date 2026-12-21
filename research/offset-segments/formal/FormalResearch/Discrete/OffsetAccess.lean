import FormalResearch.Discrete.OffsetRead
import FormalResearch.Discrete.OffsetPacked

/-!
# Direct point access to the three types of local catalog

The accessor for one record performs a length select. An unrestricted
record additionally reads its path and one crossing dictionary. No query
definition here calls a bulk decoder or expands a tree.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Direct

open Local Packed

def anchoredTape (b r : ℕ) (s : Bool) (ms : List Bool) : Tape :=
  ⟨ones ms,fun i =>
    let k := width (r-b) ms i
    if s then (b,b+k) else (r-k,r)⟩

theorem anchored_agrees (P : ℕ → ℝ) {b r : ℕ} (h : b < r) (s : Bool) :
    let v := anchoredIndex P b r s
    Agrees (anchoredTape b r s (edgeMask (r-b) v)) v := by
  intro v
  constructor
  · simp [anchoredTape,edgeMask,bit_ones]
  intro i hi
  have eq := anchored_intervals P s h
  have pos : i < (entries v).length := by simpa [anchoredTape,edgeMask,bit_ones] using hi
  rw [entry,List.getElem?_eq_getElem pos,Option.getD_some]
  change _ = (entries (anchoredIndex P b r s))[i]'pos
  rw [← List.getElem_of_eq eq]
  · simp only [widths,List.getElem_map,List.getElem_range,anchoredTape]
    rfl
  · rw [eq]; exact pos

def unrestrictedTape (b h : ℕ) (t : Compressed) : Tape :=
  let c := t.root.records
  ⟨ones c.opt,fun i =>
    let p := c.paths[i]?.getD []
    let k := width (2^h) c.opt i
    relative b (interval (Packed.cuts t) b h k p)⟩

theorem opt_agrees (P : ℕ → ℝ) (b h : ℕ) :
    Agrees (unrestrictedTape b h (Packed.encode P b h)) (unrestrictedIndex P b h) := by
  have size : (unrestrictedTape b h (Packed.encode P b h)).count =
      (entries (unrestrictedIndex P b h)).length := by
    rw [unrestrictedTape,encoded_root]
    simp [store,Local.encode,bit_ones,winners]
  refine ⟨size,?_⟩
  intro i hi
  rw [size] at hi
  have inv : relative b ∘ global b = id := by
    funext a
    simp [relative,global]
  have eq : (intervals (atPath P b h) b h (Local.encode P b h)).map (relative b) =
      entries (unrestrictedIndex P b h) := by
    rw [intervals_correct,winners,List.map_map,inv,List.map_id]
  have pos : i < (Local.encode P b h).paths.length := by simpa [Local.encode,winners] using hi
  rw [entry,List.getElem?_eq_getElem hi,Option.getD_some,← List.getElem_of_eq eq]
  rw [unrestrictedTape,encoded_root,cuts_correct]
  simp only [store,List.getElem?_eq_getElem pos,Option.getD_some,intervals,
    List.getElem_map,List.getElem_zipWith,widths,List.getElem_range]
  rw [eq]; exact hi

def tape (b h : ℕ) (t : Compressed) : Source → Tape
  | .pre => anchoredTape b (b+2^h) true t.root.records.pre
  | .suf => anchoredTape b (b+2^h) false t.root.records.suf
  | _ => unrestrictedTape b h t

def prefixAt (P : ℕ → ℝ) (b : ℕ) : Source → ℕ → ℝ
  | .pre | .suf => P
  | _ => fun i => P (i+b)

theorem tape_correct (P : ℕ → ℝ) (b h : ℕ) (s : Source) :
    let v := Origins.atType (buildBlock P b (b+2^h)) s
    Agrees (tape b h (Packed.encode P b h) s) v ∧
      ∃ q, Well (prefixAt P b s) q ∧ v = q.pack := by
  have pos : b < b+2^h := Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
  have opt : ∃ q, Well (fun i => P (i+b)) q ∧ unrestrictedIndex P b h = q.pack :=
    ⟨_,(all_offsets_envelope (fun i => P (i+b)) (b+2^h-b) (by omega)).1,rfl⟩
  cases s with
  | pre =>
    rw [tape,encoded_root]
    exact ⟨anchored_agrees P pos true,good_anchored P _ pos⟩
  | suf =>
    rw [tape,encoded_root]
    exact ⟨anchored_agrees P pos false,good_anchored P _ pos⟩
  | opt | left | right => exact ⟨opt_agrees P b h,opt⟩

def sourceRank (tags : List Source) (s : Source) (i : ℕ) :=
  (((tags.map (fun x => decide (x = s))).take i).filter id).length

def atSlot (P : ℕ → ℝ) (b h : ℕ) (t : Compressed) (j : ℕ) :=
  let tags := t.root.tags
  let s := tags[j]?.getD .pre
  (tape b h t s).price (prefixAt P b s) (sourceRank tags s j)

theorem slot_correct (P : ℕ → ℝ) (b h j : ℕ) :
    atSlot P b h (Packed.encode P b h) j =
      Origins.localPrice (Origins.follow (build P b h) []) j := by
  let s := (Packed.encode P b h).root.tags[j]?.getD .pre
  obtain ⟨a,q,w,e⟩ := tape_correct P b h s
  have tags : (Packed.encode P b h).root.tags = (build P b h).root.list.map Key.src := by
    rw [encoded_root]; rfl
  change (tape b h (Packed.encode P b h) s).price (prefixAt P b s)
    (sourceRank (Packed.encode P b h).root.tags s j) = _
  rw [price_correct a w e s]
  unfold s
  rw [tags]
  cases h <;> rfl

end FormalResearch.Discrete.Offset.Search.Direct
