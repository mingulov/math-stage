import FormalResearch.Discrete.OffsetAccess

/-!
# Probing the range index through logical compressed fields

One probe looks up a field at a specified position, locates its source
and uses the price of two adjacent intervals there (or a sentinel).
A binary search at the root and a pair of probes after each transfer
agree with the reference cascade. A local summary needs three ranks.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Direct

open Local Packed

def via (P : ℕ → ℝ) (b h : ℕ) (t : Compressed) (p : Path) (j : ℕ) :=
  let w := address b h p
  atSlot P w.1 w.2 (sub t p) j

theorem via_correct (P : ℕ → ℝ) (b h : ℕ) (p : Path) (j : ℕ) :
    via P b h (Packed.encode P b h) p j =
      Origins.localPrice (Origins.follow (build P b h) p) j := by
  rw [via,encoded_sub,slot_correct,source_sub P b h p]
  rfl

def directKey (P : ℕ → ℝ) (b h : ℕ) (t : Compressed) (i : ℕ) (f : Directory.Field) : Key :=
  let loc := Directory.locate h t.root.origins i f
  ⟨via P b h t loc.1 loc.2,f.path.length,t.root.tags[i]?.getD .pre⟩

theorem direct_key (P : ℕ → ℝ) (b h i : ℕ) (f : Directory.Field) :
    directKey P b h (Packed.encode P b h) i f =
      Origins.decodeKey h (Origins.follow (build P b h))
        (Packed.encode P b h).root.origins i f := by
  dsimp only [directKey,Origins.decodeKey]
  rw [via_correct,encoded_root]
  rfl

def test (P : ℕ → ℝ) (b h : ℕ) (t : Compressed) (α : ℝ) (i : ℕ) : Bool :=
  (t.root.origins.fields[i]?.map (fun f => passed α (directKey P b h t i f))).getD false

theorem test_correct (P : ℕ → ℝ) (b h : ℕ) (α : ℝ) :
    test P b h (Packed.encode P b h) α = probe α (build P b h).root.list := by
  funext i
  have eq : Origins.decode h (Origins.follow (build P b h))
      (Packed.encode P b h).root.origins = (build P b h).root.list := by
    rw [encoded_root]
    exact Origins.decoded P b h
  rw [test,probe,← eq,Origins.decode,List.getElem?_mapIdx]
  cases (Packed.encode P b h).root.origins.fields[i]? with
  | none => rfl
  | some f => simp only [Option.map_some,direct_key]

def binary (check : ℕ → Bool) (l r : ℕ) : ℕ → ℕ
  | 0 => l
  | f+1 =>
    if l < r then
      let m := (l+r)/2
      if check m then binary check (m+1) r f else binary check l m f
    else l

theorem binary_correct (α : ℝ) (xs : List Key) (l r fuel : ℕ) :
    binary (probe α xs) l r fuel = seek α xs l r fuel := by
  induction fuel generalizing l r with
  | zero => rfl
  | succ f ih => simp only [binary,seek,ih]

theorem tags_length (P : ℕ → ℝ) (b h : ℕ) :
    (Packed.encode P b h).root.tags.length = (build P b h).root.list.length := by
  rw [encoded_root]
  simp only [store,List.length_map]

def initial (P : ℕ → ℝ) (h : ℕ) (t : Compressed) (α : ℝ) :=
  let n := t.root.tags.length
  binary (test P 0 h t α) 0 n (n.log2+1)

theorem initial_correct (P : ℕ → ℝ) (h : ℕ) (α : ℝ) :
    initial P h (Packed.encode P 0 h) α = rootCount α (build P 0 h).root.list := by
  simp only [initial,test_correct,tags_length,binary_correct,rootCount]

theorem tag_rank (P : ℕ → ℝ) (b h z : ℕ) (s : Source) :
    sourceRank (Packed.encode P b h).root.tags s z = rank s (build P b h).root.list z := by
  rw [encoded_root]
  simp only [sourceRank,rank,store,List.map_map,Function.comp_def]

def transfer (P : ℕ → ℝ) (α : ℝ) (t : Compressed) (z : ℕ)
    (s : Source) (childBase childHeight : ℕ) (child : Compressed) :=
  let p := after (sourceRank t.root.tags s z) child.root.marks
  if test P childBase childHeight child α p then
    if test P childBase childHeight child α (p+1) then p+2 else p+1
  else p

theorem transfer_correct (P : ℕ → ℝ) (α : ℝ) (b h z : ℕ)
    (s : Source) (a k : ℕ) :
    transfer P α (Packed.encode P b h) z s a k (Packed.encode P a k) =
      down α (build P b h).root z s (build P a k) := by
  dsimp only [transfer]
  rw [tag_rank,test_correct,encoded_root]
  rfl

def summary (b h : ℕ) (t : Compressed) (z : ℕ) : Summary :=
  let readAt := fun s => (tape b h t s).chosen (sourceRank t.root.tags s z)
  let u := readAt .opt
  ⟨readAt .pre,readAt .suf,(u.1+b,u.2+b)⟩

theorem summary_correct (P : ℕ → ℝ) (b h z : ℕ) :
    summary b h (Packed.encode P b h) z = resolve (build P b h).root b z := by
  dsimp only [summary]
  simp only [tag_rank,choose_correct (tape_correct P b h .opt).1,
    choose_correct (tape_correct P b h .pre).1,choose_correct (tape_correct P b h .suf).1]
  cases h <;> rfl

end FormalResearch.Discrete.Offset.Search.Direct
