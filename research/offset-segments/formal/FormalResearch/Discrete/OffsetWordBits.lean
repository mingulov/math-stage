import FormalResearch.Discrete.OffsetFinite

/-!
# Word-aligned storage and bounded windows

Each independently aligned payload has one guard word. A short window
is computed from two adjacent words, not by indexing the original list.
A rank query uses a stored block count and the popcount of one partial
word. All ordinals are zero-based, including select's missing-one sentinel.
-/

namespace FormalResearch.Discrete.Offset.Search.Words

open Local Slots

def cells (n : ℕ) {α : Type} (f : ℕ → α) := Array.ofFn (n := n) (fun i => f i.val)
def fetch {α : Type} (a : Array α) (i : ℕ) (d : α) := a[i]?.getD d

@[simp] theorem cells_size (n : ℕ) {α : Type} (f : ℕ → α) :
    (cells n f).size = n := by simp [cells]

theorem fetch_cells {n i : ℕ} {α : Type} (f : ℕ → α) (d : α) (hi : i < n) :
    fetch (cells n f) i d = f i := by simp [fetch,cells,hi]

def mkWord (w : ℕ) (f : ℕ → Bool) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn (n := w) (fun i => f i.val))).setWidth w

theorem get_mkWord {w i : ℕ} (f : ℕ → Bool) (hi : i < w) :
    (mkWord w f).getLsbD i = f i := by
  rw [mkWord,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBoolListLE]
  simp [hi,List.getD]

structure Raw (w : ℕ) where
  size : ℕ
  words : Array (BitVec w)
  ranks : Array ℕ

def raw (w : ℕ) (xs : List Bool) : Raw w :=
  ⟨xs.length,
    cells (xs.length / w + 1) (fun j => mkWord w fun k => xs[w*j+k]?.getD false),
    cells (xs.length / w + 1) (fun j => rankBefore xs (w*j))⟩

variable {w : ℕ}

def Raw.word (a : Raw w) (q : ℕ) := fetch a.words q 0
def Raw.bit (a : Raw w) (i : ℕ) :=
  if i < a.size then (a.word (i/w)).getLsbD (i%w) else false

theorem word_correct (hw : 0 < w) (xs : List Bool) (j k : ℕ) (hk : k < w) :
    (raw w xs |>.word j).getLsbD k = xs[w*j+k]?.getD false := by
  by_cases ok : j < xs.length/w + 1
  · simp only [Raw.word,raw,fetch_cells _ _ ok,get_mkWord _ hk]
  · have lt := (Nat.div_lt_iff_lt_mul hw).mp (show xs.length / w < j by omega)
    rw [Nat.mul_comm] at lt
    simp [Raw.word,raw,fetch,Array.getElem?_eq_none (show
      (cells (xs.length / w + 1) (fun j => mkWord w fun k => xs[w*j+k]?.getD false)).size ≤ j
      by simp; omega),List.getElem?_eq_none (show xs.length ≤ w*j+k by omega)]

theorem bit_correct (hw : 0 < w) (xs : List Bool) (i : ℕ) :
    (raw w xs).bit i = xs[i]?.getD false := by
  unfold Raw.bit
  split
  · rw [word_correct hw _ _ _ (Nat.mod_lt i hw), Nat.div_add_mod]
  · next h => rw [List.getElem?_eq_none (le_of_not_gt h)]; rfl

/-- Only these two array reads are needed, even for an unaligned window. -/
def Raw.window (a : Raw w) (start count : ℕ) : List Bool :=
  let lo := a.word (start / w)
  let hi := a.word (start / w + 1)
  List.ofFn (n := min count (a.size-start)) fun i =>
    let k := start%w + i.val
    if k < w then lo.getLsbD k else hi.getLsbD (k-w)

theorem window_correct (hw : 0 < w) (xs : List Bool) (s k : ℕ) (hk : k ≤ w) :
    (raw w xs).window s k = (xs.drop s).take k := by
  apply List.ext_getElem (by simp [Raw.window,raw])
  intro i hi hj
  simp only [Raw.window,List.getElem_ofFn,List.getElem_take,List.getElem_drop]
  have z : i < min k (xs.length-s) := by simpa [List.length_take] using hj
  have v : s+i < xs.length := by omega
  have step := Nat.div_add_mod s w
  have rem := Nat.mod_lt s hw
  split
  · next h =>
    rw [word_correct hw _ _ _ h,show w*(s/w)+(s%w+i) = s+i by omega,
      List.getElem?_eq_getElem v,Option.getD_some]
  · next h =>
    rw [word_correct hw _ _ _ (by omega),Nat.mul_add,Nat.mul_one,
      show w*(s/w)+w+(s%w+i-w) = s+i by omega,List.getElem?_eq_getElem v,Option.getD_some]

def Raw.rank (a : Raw w) (i : ℕ) :=
  let k := min i a.size
  fetch a.ranks (k/w) 0 + ones (a.window (w*(k/w)) (k%w))

theorem rank_correct (hw : 0 < w) (xs : List Bool) (i : ℕ) :
    (raw w xs).rank i = rankBefore xs i := by
  let k := min i xs.length
  have hi : k/w < xs.length/w + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (min_le_right _ _))
  have eq : xs.take i = xs.take k := by simp [k]
  change fetch (cells (xs.length / w + 1) (fun j => rankBefore xs (w*j))) (k / w) 0 +
    ones ((raw w xs).window (w*(k/w)) (k%w)) = _
  rw [fetch_cells _ _ hi,window_correct hw _ _ _ (Nat.mod_lt k hw).le]
  simp only [rankBefore,ones,eq,←List.length_append,←List.filter_append,←List.take_add,
    Nat.div_add_mod]

-- The directory only needs order, the sentinel, and one local inverse.
theorem sel_le (xs : List Bool) (i : ℕ) : select i xs ≤ xs.length := by
  induction xs generalizing i with
  | nil => simp [select]
  | cons a t ih => cases a <;> cases i <;> simp [select,ih]

theorem sel_mono (xs : List Bool) {i j : ℕ} (h : i ≤ j) :
    select i xs ≤ select j xs := by
  induction xs generalizing i j with
  | nil => simp [select]
  | cons a t ih =>
    cases a <;> cases i <;> cases j <;> simp [select] at * <;> exact ih (by omega)

theorem sel_end (xs : List Bool) (i : ℕ) (h : ones xs ≤ i) :
    select i xs = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons a t ih =>
    cases a <;> cases i <;> simp only [ones,List.filter_cons, id_eq, Bool.false_eq_true,
      ↓reduceIte,List.length_cons,select] at * <;> first | omega | rw [ih _ (by omega)]

theorem sel_drop (xs : List Bool) (i j : ℕ) :
    select i xs + select j (xs.drop (select i xs)) = select (i+j) xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons a t ih =>
    cases a <;> cases i <;> simp only [select,List.drop_succ_cons,Nat.succ_add,
      List.drop_zero,Nat.zero_add] <;> first | rfl | omega | simp only [← Nat.succ_add,ih,Nat.zero_add]

theorem sel_take (xs : List Bool) (i k : ℕ) :
    select i (xs.take k) = min k (select i xs) := by
  induction xs generalizing i k with
  | nil => simp [select]
  | cons a t ih =>
    cases k <;> cases a <;> cases i <;> simp [select,ih]

theorem sel_window (hw : 0 < w) (xs : List Bool) (i j stop : ℕ)
    (hi : select (i+j) xs ≤ stop) (hk : stop - select i xs ≤ w) :
    select i xs + select j ((raw w xs).window (select i xs) (stop-select i xs)) =
      select (i+j) xs := by
  rw [window_correct hw _ _ _ hk,sel_take]
  have := sel_drop xs i j
  omega

end FormalResearch.Discrete.Offset.Search.Words
