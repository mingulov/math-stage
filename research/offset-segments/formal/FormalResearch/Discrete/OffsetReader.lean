import FormalResearch.Discrete.OffsetCapacity

/-!
# Local catalog reads in the flat, aligned image

Paths are packed strings with an explicit length. Clipping a path,
interpreting its bits and counting its zeroes are word operations. The
closed forms here do not descend an edge at a time.
-/
noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Words

variable {b : ℕ}

def jump (h : ℕ) (p : Path) :=
  let q := p.take h
  zeros q + code q * 2^(h+1-q.length)

def move (a h : ℕ) (p : Path) :=
  let q := p.take h
  (a + code q * 2^(h-q.length),h-q.length)

theorem jump_ok (h : ℕ) (p : Path) : jump h p = skip h p := by
  rw [jump,← skip_eq _ (List.length_take_le _ _)]
  induction h generalizing p with
  | zero => rfl
  | succ h ih => cases p <;> simp [skip,ih]

theorem move_ok (a h : ℕ) (p : Path) : move a h p = Local.address a h p := by
  rw [move,← address_eq _ _ _ (List.length_take_le _ _)]
  induction h generalizing p a with
  | zero => cases p <;> rfl
  | succ h ih => cases p <;> simp [Local.address,ih]

def Masks.tag (m : Masks b) (j : ℕ) : Source :=
  if m.suf.data.bit j then .suf else
  if m.opt.data.bit j then .opt else
  if m.left.data.bit j then .left else
  if m.right.data.bit j then .right else .pre

def Masks.count (m : Masks b) (s : Source) (j : ℕ) :=
  let t := match s with
    | .pre => m.pre
    | .suf => m.suf
    | .opt => m.opt
    | .left => m.left
    | .right => m.right
  t.data.rank j

theorem tag_ok (hb : 0 < b) (u : Wire.Masks) (j : ℕ) :
    (masks b u).tag j = Wire.tag u j := by
  simp only [Masks.tag,masks,pack,bit_correct (block_pos hb),Wire.tag]

theorem count_ok (hb : 0 < b) (u : Wire.Masks) (s : Source) (j : ℕ) :
    (masks b u).count s j = Wire.count u s j := by
  cases s <;> exact rank_correct (block_pos hb) _ _

def anchored (l r : ℕ) (s : Bool) (t : Tape b) : Direct.Tape :=
  ⟨t.count, fun i =>
    let k := r-l-t.sel i
    if s then (l,l+k) else (r-k,r)⟩

theorem anchored_ok (hb : 0 < b) (l r : ℕ) (s : Bool) (xs : List Bool) :
    anchored l r s (pack b xs) = Direct.anchoredTape l r s xs := by
  simp only [anchored,Direct.anchoredTape,Local.width,select_correct hb]
  rfl

def interval (t : Image b) (j a h k : ℕ) (p : Path) : Segment :=
  let w := move a h p
  let i := if w.2 = 0 then w.1 else
    let u := load t (j+jump h p)
    let r := u.lengths.data.rank (2^w.2-k)
    w.1 + (u.starts.sel r - r)
  (i,i+k)

variable {t : Image b} {j a h : ℕ} {u : Wire.Image} {P : ℕ → ℝ}

theorem interval_ok (hb : 0 < b) (ok : At t j h u) (a k : ℕ) (p : Path) :
    interval t j a h k p = Local.interval (Wire.cuts u) a h k p := by
  simp only [interval,move_ok,jump_ok,ok p,node,select_correct hb]
  simp only [pack,rank_correct (block_pos hb),Local.interval,Local.start,Wire.cuts]

def free (t : Image b) (j a h : ℕ) : Direct.Tape :=
  let c := load t j
  ⟨c.opt.count,fun i =>
    let p := (c.routes.get i).getD []
    let k := 2^h - c.opt.sel i
    Local.relative a (interval t j a h k p)⟩

theorem path_ok (hb : 0 < b) (P : ℕ → ℝ) (a h i : ℕ) (wide : 4*h ≤ block b) :
    let c := (Wire.encode P a h).root.routes
    ((fields b c).get i).getD [] = Wire.pathAt c i := by
  rw [Wire.root_eq,Packed.encoded_root]
  dsimp only [Wire.store,Packed.store]
  rw [get_field hb _ (routes_short P a h wide),Wire.pathAt]
  split <;> rfl

theorem free_ok (hb : 0 < b) (wide : 4*h ≤ block b) (ok : At t j h (Wire.encode P a h)) :
    free t j a h = Wire.freeTape a h (Wire.encode P a h) := by
  simp only [free,ok.here,node,path_ok hb P a h _ wide,select_correct hb,interval_ok hb ok,
    Wire.freeTape,Local.width]
  rfl

def tape (t : Image b) (j a h : ℕ) : Source → Direct.Tape
  | .pre => anchored a (a+2^h) true (load t j).pre
  | .suf => anchored a (a+2^h) false (load t j).suf
  | _ => free t j a h

theorem tape_ok (hb : 0 < b) (wide : 4*h ≤ block b) (ok : At t j h (Wire.encode P a h))
    (s : Source) :
    tape t j a h s = Wire.tape a h (Wire.encode P a h) s := by
  cases s <;> simp only [tape,Wire.tape,ok.here,node,anchored_ok hb,free_ok hb wide ok]

def summary (t : Image b) (j a h z : ℕ) : Summary :=
  let readAt := fun s => (tape t j a h s).chosen ((load t j).source.count s z)
  let u := readAt .opt
  ⟨readAt .pre,readAt .suf,(u.1+a,u.2+a)⟩

theorem summary_ok (hb : 0 < b) (wide : 4*h ≤ block b)
    (ok : At t j h (Wire.encode P a h)) (z : ℕ) :
    summary t j a h z = Wire.summary a h (Wire.encode P a h) z := by
  simp only [summary,Wire.summary,tape_ok hb wide ok,ok.here,node,count_ok hb]

end FormalResearch.Discrete.Offset.Search.Words
