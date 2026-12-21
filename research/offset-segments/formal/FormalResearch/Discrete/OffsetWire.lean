import FormalResearch.Discrete.OffsetSize

/-!
# A range index retaining only trees of bit vectors

The real prefix table lives outside Image. Every payload in Image, including
those of the origin directory and crossing lists, is a list of Booleans.
No explicit fields, paths, source labels or even counts are retained.
Read a single path with two selects; rank in one of five source masks
and use a bit test to determine the local source at a designated position.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Wire

structure Masks where
  pre : List Bool
  suf : List Bool
  opt : List Bool
  left : List Bool
  right : List Bool

def column (ms : Masks) : Source → List Bool
  | .pre => ms.pre
  | .suf => ms.suf
  | .opt => ms.opt
  | .left => ms.left
  | .right => ms.right

def masks (xs : List Source) : Masks :=
  let one := fun s => xs.map (fun x => decide (x = s))
  ⟨one .pre,one .suf,one .opt,one .left,one .right⟩

def count (ms : Masks) (s : Source) (z : ℕ) := Local.rankBefore (column ms s) z

def tag (ms : Masks) (j : ℕ) : Source :=
  if ms.suf[j]?.getD false then .suf else
  if ms.opt[j]?.getD false then .opt else
  if ms.left[j]?.getD false then .left else
  if ms.right[j]?.getD false then .right else .pre

theorem count_ok (xs : List Source) (s : Source) (z : ℕ) :
    count (masks xs) s z = Direct.sourceRank xs s z := by
  cases s <;> rfl

theorem tag_ok (xs : List Source) (j : ℕ) :
    tag (masks xs) j = xs[j]?.getD .pre := by
  simp only [tag,masks,List.getElem?_map]
  cases xs[j]? with
  | none => rfl
  | some s => cases s <;> rfl

def streamLength (c : Stream.Code) := Local.ones c.marks - 1

private theorem delimit_ones (xs : List Path) :
    Local.ones (Stream.delimit xs) = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    have z : (List.replicate a.length false).filter id = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp [(List.mem_replicate.mp hx).2]
    simp only [Local.ones] at *
    simp [Stream.delimit,List.filter_append,z,ih]

theorem stream_length (xs : List Path) : streamLength (Stream.pack xs) = xs.length := by
  simp only [streamLength,Stream.pack,delimit_ones,Nat.add_sub_cancel]

def pathAt (c : Stream.Code) (j : ℕ) : Path :=
  if j < streamLength c then Stream.atIndex c j else []

theorem path_ok (xs : List Path) (j : ℕ) :
    pathAt (Stream.pack xs) j = xs[j]?.getD [] := by
  rw [pathAt,stream_length]
  split
  · next h => rw [Stream.read_at _ _ h,List.getElem?_eq_getElem h,Option.getD_some]
  · next h => rw [List.getElem?_eq_none (le_of_not_gt h)]; rfl

structure Node where
  pre : List Bool
  suf : List Bool
  opt : List Bool
  routes : Stream.Code
  central : Local.Crossings
  fields : Stream.Code
  aux : Directory.Table
  source : Masks
  marks : List Bool

inductive Image where
  | leaf (c : Node)
  | fork (c : Node) (left right : Image)

def Image.root : Image → Node
  | .leaf c | .fork c _ _ => c

def store (h : ℕ) (c : Packed.Node) : Node :=
  let v := c.records
  ⟨v.pre,v.suf,v.opt,Stream.pack v.paths,v.central,
   Stream.pack (c.origins.fields.map (Stream.encodeField h)),c.origins.aux,
   masks c.tags,c.marks⟩

def encode (P : ℕ → ℝ) (b : ℕ) : ℕ → Image
  | 0 => .leaf (store 0 (Packed.store P b 0))
  | h+1 => .fork (store (h+1) (Packed.store P b (h+1)))
      (encode P b h) (encode P (b+2^h) h)

theorem root_eq (P : ℕ → ℝ) (b h : ℕ) :
    (encode P b h).root = store h (Packed.encode P b h).root := by
  cases h <;> rfl

def sub (t : Image) : Path → Image
  | [] => t
  | side :: path =>
    match t with
    | .leaf c => .leaf c
    | .fork _ L R => sub (if side then R else L) path

theorem sub_eq (P : ℕ → ℝ) (b h : ℕ) (p : Path) :
    let w := Local.address b h p
    sub (encode P b h) p = encode P w.1 w.2 := by
  induction h generalizing b p with
  | zero => cases p <;> rfl
  | succ h ih =>
    cases p with
    | nil => rfl
    | cons side t => cases side <;> simp [encode,sub,Local.address,ih]

def cuts (t : Image) (p : Path) := (sub t p).root.central

theorem cuts_eq (P : ℕ → ℝ) (b h : ℕ) :
    cuts (encode P b h) = Packed.cuts (Packed.encode P b h) := by
  funext p
  rw [cuts,sub_eq,root_eq,Packed.cuts,Packed.encoded_sub]
  rfl

def fieldAt (h : ℕ) (c : Stream.Code) (j : ℕ) : Option Directory.Field :=
  if j < streamLength c then some (Stream.decodeField h (Stream.atIndex c j)) else none

theorem field_ok (P : ℕ → ℝ) (b h j : ℕ) :
    fieldAt h (encode P b h).root.fields j = (Packed.encode P b h).root.origins.fields[j]? := by
  rw [root_eq,Packed.encoded_root]
  dsimp only [store,Packed.store]
  rw [fieldAt,stream_length,List.length_map]
  split
  · next valid => rw [List.getElem?_eq_getElem valid,Stream.recovered P b h j valid]
  · next h => rw [List.getElem?_eq_none (le_of_not_gt h)]

end FormalResearch.Discrete.Offset.Search.Wire
