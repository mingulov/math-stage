import FormalResearch.Discrete.OffsetCounts

/-!
# Packing bounded logical fields as variable-length bit strings

Two bitstreams: concatenated payload and a delimiter vector. Two selects
and a slice retrieve any one field. A path of d bits and its slot data
occupy exactly 4d bits before the delimiters. Here the binary digits and
slices are logical lists, not word-RAM implementations of bit operations.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Stream

structure Code where
  data : List Bool
  marks : List Bool

def delimit : List Path → List Bool
  | [] => [true]
  | x :: t => true :: (List.replicate x.length false ++ delimit t)

def pack (xs : List Path) : Code := ⟨xs.flatten,delimit xs⟩

def Code.bits (c : Code) := c.data.length + c.marks.length

theorem delimiter_count (xs : List Path) :
    (delimit xs).length = xs.flatten.length + xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [delimit,ih]; omega

theorem cost (xs : List Path) :
    (pack xs).bits = 2*(xs.map List.length).sum + xs.length + 1 := by
  simp only [Code.bits,pack,delimiter_count,List.length_flatten]
  omega

private theorem front (xs : List Path) : Slots.select 0 (delimit xs) = 0 := by
  cases xs <;> rfl

theorem boundary (a b : List Path) :
    Slots.select a.length (delimit (a ++ b)) = a.length + a.flatten.length := by
  induction a with
  | nil => simp [front]
  | cons x t ih =>
    rw [List.length_cons,List.cons_append,delimit,Slots.select,Slots.select_zeros,ih]
    simp only [List.flatten_cons,List.length_append]
    omega

def atIndex (c : Code) (i : ℕ) : Path :=
  let a := Slots.select i c.marks - i
  let b := Slots.select (i+1) c.marks - (i+1)
  (c.data.drop a).take (b-a)

theorem one (a b : List Path) (x : Path) :
    atIndex (pack (a++x::b)) a.length = x := by
  have right : Slots.select (a.length+1) (delimit (a++x::b)) =
      a.length + 1 + (a.flatten.length + x.length) := by
    simpa [List.append_assoc] using boundary (a++[x]) b
  dsimp only [atIndex,pack]
  rw [boundary,right,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,
    List.flatten_append,List.flatten_cons,List.drop_left,List.take_left]

theorem read_at (xs : List Path) (i : ℕ) (valid : i < xs.length) :
    atIndex (pack xs) i = xs[i] := by
  have split := List.take_append_drop i xs
  rw [List.drop_eq_getElem_cons valid] at split
  have eq := one (xs.take i) (xs.drop (i+1)) xs[i]
  rw [List.length_take,min_eq_left valid.le,split] at eq
  exact eq

/-- Low digit first. -/
def digits : ℕ → ℕ → Path
  | 0, _ => []
  | n+1, x => decide (x%2 = 1) :: digits n (x/2)

def value : Path → ℕ
  | [] => 0
  | b :: t => (if b then 1 else 0) + 2 * value t

theorem digit_count (n x : ℕ) : (digits n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [digits,ih]

theorem inverse (n x : ℕ) (fits : x < 2^n) : value (digits n x) = x := by
  induction n generalizing x with
  | zero => simp [digits,value]; omega
  | succ n ih =>
    rw [pow_succ] at fits
    rw [digits,value,ih _ (by omega)]
    split <;> simp_all only [decide_eq_true_eq] <;> omega

open Directory

def encodeField (h : ℕ) (f : Field) : Path :=
  let d := f.path.length
  f.path ++ if h < 2*d then digits (3*d) f.z else digits (2*d) f.u ++ digits d f.z

def decodeField (h : ℕ) (x : Path) : Field :=
  let d := x.length / 4
  let tail := x.drop d
  let p := x.take d
  if h < 2*d then ⟨p,0,value tail⟩ else ⟨p,value (tail.take (2*d)),value (tail.drop (2*d))⟩

theorem width (h : ℕ) (f : Field) :
    (encodeField h f).length = 4*f.path.length := by
  dsimp only [encodeField]
  split <;> simp only [List.length_append,digit_count] <;> omega

def Fits (h : ℕ) (f : Field) :=
  let d := f.path.length
  (h < 2*d → f.u = 0 ∧ f.z < 2^(3*d)) ∧
  (2*d ≤ h → f.u < 2^(2*d) ∧ f.z < 2^d)

theorem field_inverse (h : ℕ) (f : Field) (ok : Fits h f) :
    decodeField h (encodeField h f) = f := by
  have d : (encodeField h f).length / 4 = f.path.length := by rw [width]; omega
  dsimp only [decodeField]
  rw [d]
  dsimp only [encodeField]
  rw [List.take_left,List.drop_left]
  by_cases deep : h < 2*f.path.length
  · obtain ⟨u,z⟩ := ok.1 deep
    rw [if_pos deep,if_pos deep,inverse _ _ z,← u]
  · obtain ⟨u,z⟩ := ok.2 (le_of_not_gt deep)
    rw [if_neg deep,if_neg deep,List.take_left' (digit_count _ _),
      List.drop_left' (digit_count _ _),inverse _ _ u,inverse _ _ z]

theorem field_fits (P : ℕ → ℝ) (b h i : ℕ) (x : Row) (hx : x ∈ Origins.annotated P b h) :
    Fits h (field h (Origins.annotated P b h) i x) := by
  have bounds := Origins.field_bound P b h i x hx
  have four : (4:ℕ)^x.path.length = 2^(2*x.path.length) := by
    rw [pow_mul,show (2:ℕ)^2 = 4 from rfl]
  dsimp only at bounds
  rw [four] at bounds
  have path : (field h (Origins.annotated P b h) i x).path = x.path := by
    unfold field
    split_ifs <;> simp_all only
  dsimp only [Fits]
  rw [path]
  refine ⟨fun deep => ⟨?_,bounds.2.1⟩,fun z => ⟨bounds.1,bounds.2.2 z⟩⟩
  unfold field
  split <;> rfl

theorem recovered (P : ℕ → ℝ) (b h i : ℕ)
    (valid : i < (Directory.encode h (Origins.annotated P b h)).fields.length) :
    let fs := (Directory.encode h (Origins.annotated P b h)).fields
    decodeField h (atIndex (pack (fs.map (encodeField h))) i) = fs[i] := by
  intro fs
  rw [read_at _ _ (by simpa using valid),List.getElem_map]
  apply field_inverse
  have len : i < (Origins.annotated P b h).length := by simpa [Directory.encode] using valid
  change Fits h (((Origins.annotated P b h).mapIdx (field h (Origins.annotated P b h)))[i]'(by simpa using len))
  rw [List.getElem_mapIdx]
  exact field_fits _ _ _ _ _ (List.getElem_mem len)

end FormalResearch.Discrete.Offset.Search.Stream
