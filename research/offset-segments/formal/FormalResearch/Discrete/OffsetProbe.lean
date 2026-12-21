import FormalResearch.Discrete.OffsetWire

/-!
# One demand-driven key comparison using only the retained bit vectors

At each step only the requested position is decoded. The prefix table is
used in recomputing a breakpoint, never to find an origin or a slot.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Wire

def freeTape (b h : ℕ) (t : Image) : Direct.Tape :=
  let c := t.root
  ⟨Local.ones c.opt,fun i =>
    let p := pathAt c.routes i
    let k := Local.width (2^h) c.opt i
    Local.relative b (Local.interval (cuts t) b h k p)⟩

def tape (b h : ℕ) (t : Image) : Source → Direct.Tape
  | .pre => Direct.anchoredTape b (b+2^h) true t.root.pre
  | .suf => Direct.anchoredTape b (b+2^h) false t.root.suf
  | _ => freeTape b h t

theorem tape_eq (P : ℕ → ℝ) (b h : ℕ) (s : Source) :
    tape b h (encode P b h) s = Direct.tape b h (Packed.encode P b h) s := by
  cases s <;> simp only [tape,Direct.tape,freeTape,Direct.unrestrictedTape,cuts_eq,
    root_eq,store,path_ok]

def price (P : ℕ → ℝ) (b h : ℕ) (t : Image) (j : ℕ) :=
  let s := tag t.root.source j
  (tape b h t s).price (Direct.prefixAt P b s) (count t.root.source s j)

theorem price_eq (P : ℕ → ℝ) (b h j : ℕ) :
    price P b h (encode P b h) j = Direct.atSlot P b h (Packed.encode P b h) j := by
  simp only [price,Direct.atSlot,root_eq,store,tag_ok,count_ok,tape_eq]

def key (P : ℕ → ℝ) (b h : ℕ) (t : Image) (i : ℕ) (f : Directory.Field) : Key :=
  let loc := Directory.locate h ⟨[],t.root.aux⟩ i f
  let w := Local.address b h loc.1
  ⟨price P w.1 w.2 (sub t loc.1) loc.2,f.path.length,tag t.root.source i⟩

theorem key_eq (P : ℕ → ℝ) (b h i : ℕ) (f : Directory.Field) :
    key P b h (encode P b h) i f = Direct.directKey P b h (Packed.encode P b h) i f := by
  simp only [key,Direct.directKey,Direct.via,Directory.locate,root_eq,store,
    sub_eq,Packed.encoded_sub,price_eq,tag_ok]

def test (P : ℕ → ℝ) (b h : ℕ) (t : Image) (α : ℝ) (i : ℕ) : Bool :=
  ((fieldAt h t.root.fields i).map (fun f => passed α (key P b h t i f))).getD false

theorem test_eq (P : ℕ → ℝ) (b h : ℕ) (α : ℝ) :
    test P b h (encode P b h) α = Direct.test P b h (Packed.encode P b h) α := by
  funext i
  simp only [test,Direct.test,field_ok,key_eq]

def initial (P : ℕ → ℝ) (h : ℕ) (t : Image) (α : ℝ) :=
  let n := t.root.source.pre.length
  Direct.binary (test P 0 h t α) 0 n (n.log2+1)

theorem root_size (P : ℕ → ℝ) (b h : ℕ) :
    (encode P b h).root.source.pre.length = (Packed.encode P b h).root.tags.length := by
  simp only [root_eq,store,masks,List.length_map]

theorem initial_eq (P : ℕ → ℝ) (h : ℕ) (α : ℝ) :
    initial P h (encode P 0 h) α = Direct.initial P h (Packed.encode P 0 h) α := by
  simp only [initial,Direct.initial,root_size,test_eq]

def transfer (P : ℕ → ℝ) (α : ℝ) (t : Image) (z : ℕ)
    (s : Source) (childBase childHeight : ℕ) (child : Image) :=
  let p := after (count t.root.source s z) child.root.marks
  if test P childBase childHeight child α p then
    if test P childBase childHeight child α (p+1) then p+2 else p+1
  else p

theorem transfer_eq (P : ℕ → ℝ) (α : ℝ) (b h z : ℕ) (s : Source) (a k : ℕ) :
    transfer P α (encode P b h) z s a k (encode P a k) =
      Direct.transfer P α (Packed.encode P b h) z s a k (Packed.encode P a k) := by
  simp only [transfer,Direct.transfer,root_eq,store,test_eq,count_ok]

def summary (b h : ℕ) (t : Image) (z : ℕ) : Summary :=
  let readAt := fun s => (tape b h t s).chosen (count t.root.source s z)
  let u := readAt .opt
  ⟨readAt .pre,readAt .suf,(u.1+b,u.2+b)⟩

theorem summary_eq (P : ℕ → ℝ) (b h z : ℕ) :
    summary b h (encode P b h) z = Direct.summary b h (Packed.encode P b h) z := by
  simp only [summary,Direct.summary,root_eq,store,count_ok,tape_eq]

end FormalResearch.Discrete.Offset.Search.Wire
