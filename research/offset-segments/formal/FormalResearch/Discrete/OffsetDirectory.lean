import FormalResearch.Discrete.OffsetAccelerated

/-!
# An origin directory built from the full list of annotated positions

The annotations only exist during construction. A field supplies a downward
path, the count within one block, and a low part (or a full slot if deep).
The directory of unary strings is indexed by path and empty outside the
nontrivial shallow depths. All retained data is finite. The functions are extensional specifications:
no Lean heap-size or evaluation-time claim is made.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search

abbrev Path := List Bool

structure Row where
  key : Key
  path : Path
  slot : ℕ

def Ordered (xs : List Row) :=
  xs.Pairwise (fun a b => a.path = b.path → a.slot < b.slot)

def LocalSlots (xs : List Row) :=
  ∀ i, ∀ h : i < xs.length, xs[i].path = [] → xs[i].slot = i

namespace Directory

/-- At most n blocks; the fuel in an actual call is the list length. -/
def chunks {α : Type} (w : ℕ) (xs : List α) : ℕ → List (List α)
  | 0 => []
  | n+1 => if xs.isEmpty then [] else xs.take w :: chunks w (xs.drop w) n

private theorem chunks_flat {α : Type} (w n : ℕ) (xs : List α) (hw : 0 < w)
    (fuel : xs.length ≤ n) : (chunks w xs n).flatten = xs := by
  induction n generalizing xs with
  | zero => simp only [Nat.le_zero, List.length_eq_zero_iff] at fuel; simp [chunks,fuel]
  | succ n ih =>
    rw [chunks]
    split
    · next emp => simpa using (List.isEmpty_iff.mp emp).symm
    · rw [List.flatten_cons, ih _ (by rw [List.length_drop]; omega),List.take_append_drop]

/-- Positions preceding p inside its own block. -/
def previous {α : Type} (w p : ℕ) (xs : List α) :=
  (xs.drop (w*(p/w))).take (p%w)

private theorem chunks_position {α : Type} (w n p : ℕ) (xs : List α) (hw : 0 < w)
    (fuel : xs.length ≤ n) (hp : p < xs.length) :
    ∃ a b rest, chunks w xs n = a ++ (previous w p xs ++ xs[p]::rest)::b ∧
      a.length = p/w := by
  induction n generalizing xs p with
  | zero => omega
  | succ n ih =>
    have ne : ¬xs.isEmpty = true := by
      intro emp
      rw [List.isEmpty_iff.mp emp, List.length_nil] at hp
      omega
    rw [chunks,if_neg ne]
    by_cases small : p < w
    · have h : p < (xs.take w).length := by simp; omega
      refine ⟨[],chunks w (xs.drop w) n,(xs.take w).drop (p+1),?_,?_⟩
      · have eq := List.take_append_drop p (xs.take w)
        rw [List.drop_eq_getElem_cons h,List.getElem_take,List.take_take,min_eq_left small.le] at eq
        simp only [previous,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,
          Nat.mul_zero,List.drop_zero,List.nil_append,eq]
      · simp [Nat.div_eq_of_lt small]
    have big : w ≤ p := by omega
    have le : p-w < (xs.drop w).length := by rw [List.length_drop]; omega
    obtain ⟨a,b,t,eq,len⟩ := ih (p-w) (xs.drop w) (by rw [List.length_drop]; omega) le
    have pr : previous w p xs = previous w (p-w) (xs.drop w) := by
      rw [previous,previous,Nat.div_eq_sub_div hw big,Nat.mod_eq_sub_mod big,
        Nat.mul_succ,List.drop_drop,Nat.add_comm]
    refine ⟨xs.take w :: a,b,t,?_,?_⟩
    · rw [List.cons_append,pr,eq,List.getElem_drop]
      simp only [Nat.add_sub_of_le big]
    · rw [List.length_cons,len,Nat.div_eq_sub_div hw big]

def slots (path : Path) (xs : List Row) :=
  (xs.filter (fun x => decide (x.path = path))).map Row.slot

theorem slots_increasing {xs : List Row} (h : Ordered xs) (path : Path) :
    (slots path xs).Pairwise (· < ·) := by
  rw [slots,List.pairwise_map,List.pairwise_filter]
  apply List.Pairwise.imp _ h
  intro a b prior ha hb
  exact prior ((of_decide_eq_true ha).trans (of_decide_eq_true hb).symm)

def groups (path : Path) (xs : List Row) :=
  (chunks (4^path.length) xs xs.length).map (slots path)

theorem groups_flat (path : Path) (xs : List Row) :
    (groups path xs).flatten = slots path xs := by
  let cs := chunks (4^path.length) xs xs.length
  have eq : cs.flatten = xs := chunks_flat _ _ _ (Nat.pow_pos (by decide)) le_rfl
  calc
    _ = slots path cs.flatten := by
      simp only [slots,List.filter_flatten,List.map_flatten,List.map_map,Function.comp_def,
        groups,cs]
      rfl
    _ = _ := by rw [eq]

def inside (path : Path) (p : ℕ) (xs : List Row) :=
  (slots path (previous (4^path.length) p xs)).length

theorem inside_bound (path : Path) (p : ℕ) (xs : List Row) :
    inside path p xs < 4^path.length := by
  unfold inside slots previous
  rw [List.length_map]
  apply lt_of_le_of_lt (List.length_filter_le _ _)
  rw [List.length_take]
  exact lt_of_le_of_lt (min_le_left _ _) (Nat.mod_lt _ (Nat.pow_pos (by decide)))

structure Entry where
  counts : List Bool
  high : List Bool

def entry (xs : List Row) (path : Path) : Entry :=
  let chunks := groups path xs
  ⟨Slots.markers chunks,Slots.high (2^path.length) chunks⟩

def recover (e : Entry) (path : Path) (p u low : ℕ) :=
  let i := Slots.rankAt e.counts (p / 4^path.length) u
  Slots.slotAt e.high (2^path.length) i low

/-- The arithmetic decoder now applies at every actual position,
including incomplete final blocks and any number of empty owner blocks. -/
theorem recover_position {xs : List Row} (sorted : Ordered xs) {p : ℕ}
    (hp : p < xs.length) :
    let path := xs[p].path
    recover (entry xs path) path p (inside path p xs)
      (xs[p].slot % (2^path.length)) = xs[p].slot := by
  intro path
  let w := 4^path.length
  obtain ⟨a,b,t,eq,num⟩ := chunks_position w xs.length p xs
    (Nat.pow_pos (by decide)) le_rfl hp
  let pre := a.map (slots path)
  let post := b.map (slots path)
  let left := slots path (previous w p xs)
  let right := slots path t
  have g : groups path xs = pre ++ (left ++ xs[p].slot::right)::post := by
    change (chunks w xs xs.length).map (slots path) = _
    rw [eq,List.map_append,List.map_cons]
    simp [pre,post,left,right,slots,path]
  have prior : ∀ i ∈ pre.flatten ++ left, i ≤ xs[p].slot := by
    have z := slots_increasing sorted path
    rw [← groups_flat,g,List.flatten_append,List.flatten_cons,← List.append_assoc,
      ← List.append_assoc,List.append_assoc (pre.flatten ++ left),List.cons_append] at z
    have all := (List.pairwise_append.mp z).2.2
    exact fun i hi => (all i hi _ List.mem_cons_self).le
  have cnt : pre.length = p / 4^path.length := by simpa [pre,w] using num
  change Slots.slotAt (Slots.high _ (groups path xs)) _
    (Slots.rankAt (Slots.markers (groups path xs)) _ left.length) _ = _
  rw [g,← cnt]
  exact (Slots.source_roundtrip pre post left right _ _ prior).2


/-- Logical contents of a field: the path, a within-block count and a low
part. At depth zero both integers are absent; at deep origins the latter
stores the whole slot. Path length is supplied by field delimiters. -/
structure Field where
  path : Path
  u : ℕ
  z : ℕ

def field (h : ℕ) (xs : List Row) (p : ℕ) (a : Row) : Field :=
  if a.path = [] then ⟨[],0,0⟩
  else if h < 2*a.path.length then ⟨a.path,0,a.slot⟩
  else ⟨a.path,inside a.path p xs,a.slot % 2^a.path.length⟩

/-- A finite tree, not an oracle or a closure over the input rows. -/
inductive Table where
  | empty
  | node (payload : Entry) (left right : Table)

def Table.lookup : Table → Path → Entry
  | .empty, _ => ⟨[],[]⟩
  | .node e _ _, [] => e
  | .node _ l r, side :: path => (if side then r else l).lookup path

def payload (xs : List Row) (p : Path) :=
  if p = [] then Entry.mk [] [] else entry xs p

def table (xs : List Row) (p : Path) : ℕ → Table
  | 0 => .node (payload xs p) .empty .empty
  | h+1 => .node (payload xs p)
      (table xs (p ++ [false]) h) (table xs (p ++ [true]) h)

theorem table_lookup (xs : List Row) (p q : Path) (h : ℕ) (len : q.length ≤ h) :
    (table xs p h).lookup q = payload xs (p ++ q) := by
  induction h generalizing p q with
  | zero =>
    have : q = [] := by simpa using len
    simp [this,table,Table.lookup]
  | succ h ih =>
    cases q with
    | nil => simp [table,Table.lookup]
    | cons side t =>
      have size : t.length ≤ h := Nat.le_of_succ_le_succ len
      cases side <;> simp [table,Table.lookup,ih _ _ size]

def Table.size : Table → ℕ
  | .empty => 0
  | .node _ l r => l.size + r.size + 1

theorem table_size (xs : List Row) (p : Path) (h : ℕ) :
    (table xs p h).size + 1 = 2^(h+1) := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih =>
    rw [table,Table.size,pow_succ]
    have := ih (p ++ [false])
    have := ih (p ++ [true])
    omega

structure Code where
  fields : List Field
  aux : Table

def encode (h : ℕ) (xs : List Row) : Code :=
  ⟨xs.mapIdx (field h xs),table xs [] (h/2)⟩

def locate (h : ℕ) (c : Code) (p : ℕ) (f : Field) : Path × ℕ :=
  (f.path, if f.path = [] then p else
    if h < 2*f.path.length then f.z else recover (c.aux.lookup f.path) f.path p f.u f.z)

theorem locate_correct (h : ℕ) {xs : List Row} (order : Ordered xs)
    (slots : LocalSlots xs) (p : ℕ) (hp : p < xs.length) :
    let c := encode h xs
    locate h c p (c.fields[p]'(by simp [c,encode,hp])) = (xs[p].path,xs[p].slot) := by
  dsimp only [encode]
  rw [List.getElem_mapIdx]
  by_cases root : xs[p].path = []
  · simp [field,locate,root, slots p hp root]
  by_cases deep : h < 2*xs[p].path.length
  · simp [field,locate,root,deep]
  have lim : xs[p].path.length ≤ h/2 := by omega
  simp [field,locate,root,deep,table_lookup xs [] _ _ lim,payload,recover_position order hp]

end Directory
end FormalResearch.Discrete.Offset.Search
