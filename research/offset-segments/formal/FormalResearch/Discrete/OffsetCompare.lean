import FormalResearch.Discrete.OffsetReader

/-!
# From a packed field to one key test

One origin jump, no chain of recursive key reconstructions. The shallow
case uses a direct directory address and two selects. The two local
intervals needed for a price may each make one more crossing jump.
-/
noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Words

variable {b : ℕ} {t : Image b} {j a h : ℕ} {P : ℕ → ℝ}

def locate (c : Node b) (h i : ℕ) (f : Directory.Field) :=
  if f.path = [] then i else
  if h < 2*f.path.length then f.z else
    let e := fetch c.aux (jump (h/2) f.path) (pair b ⟨[],[]⟩)
    let k := i / 4^f.path.length
    let r := e.counts.sel k - k + f.u
    2^f.path.length * (e.high.sel r - r) + f.z

theorem locate_ok (hb : 0 < b) (P : ℕ → ℝ) (a h i : ℕ) (f : Directory.Field) :
    let c := (Wire.encode P a h).root
    locate (node b c) h i f = (Directory.locate h ⟨[],c.aux⟩ i f).2 := by
  rw [Wire.root_eq,Packed.encoded_root]
  simp only [locate,node,jump_ok,Wire.store,Packed.store,Directory.encode,Directory.locate]
  split_ifs
  · rfl
  · rfl
  · have fit : f.path.length ≤ h/2 := by omega
    simp only [fetch,List.getElem?_toArray,rows_at _ _ _ _ _ fit,Option.getD_some,pair,
      select_correct hb,Directory.recover,Slots.rankAt,Slots.slotAt]

def price (P : ℕ → ℝ) (t : Image b) (j a h k : ℕ) :=
  let u := (load t j).source
  let s := u.tag k
  (tape t j a h s).price (Direct.prefixAt P a s) (u.count s k)

theorem price_ok (hb : 0 < b) (wide : 4*h ≤ block b)
    (ok : At t j h (Wire.encode P a h)) (k : ℕ) :
    price P t j a h k = Wire.price P a h (Wire.encode P a h) k := by
  simp only [price,Wire.price,ok.here,node,tape_ok hb wide ok,tag_ok hb,count_ok hb]

def key (P : ℕ → ℝ) (t : Image b) (j a h i : ℕ) (f : Directory.Field) : Key :=
  let c := load t j
  let w := move a h f.path
  ⟨price P t (j+jump h f.path) w.1 w.2 (locate c h i f),f.path.length,c.source.tag i⟩

theorem key_ok (hb : 0 < b) (wide : 4*h ≤ block b)
    (ok : At t j h (Wire.encode P a h)) (i : ℕ) (f : Directory.Field) :
    key P t j a h i f = Wire.key P a h (Wire.encode P a h) i f := by
  have sub := ok.below a f.path
  rw [Wire.sub_eq] at sub
  have fit : 4*(Local.address a h f.path).2 ≤ block b := by rw [address_height]; omega
  have eq := price_ok hb fit sub
  simp only [key,move_ok,jump_ok,ok.here,locate_ok hb P a h,eq]
  simp only [Wire.key,node,tag_ok hb,Directory.locate,Wire.sub_eq]

def fieldAt (t : Image b) (j h i : ℕ) :=
  ((load t j).fields.get i).map (Stream.decodeField h)

theorem fieldAt_ok (hb : 0 < b) (wide : 4*h ≤ block b)
    (ok : At t j h (Wire.encode P a h)) (i : ℕ) :
    fieldAt t j h i = Wire.fieldAt h (Wire.encode P a h).root.fields i := by
  rw [fieldAt,ok.here,Wire.root_eq,Packed.encoded_root]
  dsimp only [node,Wire.store,Packed.store]
  rw [get_field hb _ (fields_short P a h wide),Wire.fieldAt]
  split <;> rfl

def test (P : ℕ → ℝ) (t : Image b) (j a h : ℕ) (α : ℝ) (i : ℕ) :=
  ((fieldAt t j h i).map (fun f => passed α (key P t j a h i f))).getD false

theorem test_ok (hb : 0 < b) (wide : 4*h ≤ block b)
    (ok : At t j h (Wire.encode P a h)) (α : ℝ) :
    test P t j a h α = Wire.test P a h (Wire.encode P a h) α := by
  funext i
  simp only [test,Wire.test,fieldAt_ok hb wide ok,key_ok hb wide ok]

def anchor (t : Image b) (j z : ℕ) (s : Source) (child : ℕ) :=
  match (load t j).source.count s z with
  | 0 => 0
  | k+1 => (load t child).marks.sel k + 1

theorem anchor_ok {u v : Wire.Image} {k d : ℕ} (hb : 0 < b)
    (ok : At t j h u) (down : At t k d v) (z : ℕ) (s : Source) :
    anchor t j z s k = after (Wire.count u.root.source s z) v.root.marks := by
  simp only [anchor,ok.here,down.here,node,count_ok hb,select_correct hb]
  cases Wire.count u.root.source s z <;> rfl

end FormalResearch.Discrete.Offset.Search.Words
