import FormalResearch.Discrete.OffsetAccelerated

/-!
# Length masks and unary crossing starts

A descending list of distinct lengths is encoded as an actual bitvector of
length m. Membership rank is zero-based; select in a unary difference code
recovers a relative start. The next files establish these inputs for every
local unrestricted, prefix and suffix catalog.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Local

def Bounded (m : ℕ) (ks : List ℕ) :=
  ks.Pairwise (· > ·) ∧ ∀ k ∈ ks, 0 < k ∧ k ≤ m

def bits (m : ℕ) : List ℕ → List Bool
  | [] => List.replicate m false
  | k::ks => List.replicate (m-k) false ++ true :: bits (k-1) ks

def ones (xs : List Bool) := (xs.filter id).length

def rankBefore (xs : List Bool) (i : ℕ) := ones (xs.take i)

def width (m : ℕ) (xs : List Bool) (i : ℕ) := m - Slots.select i xs

def widths (m : ℕ) (xs : List Bool) := (List.range (ones xs)).map (width m xs)

variable {ks : List ℕ} {m k i : ℕ}

private theorem cons_bound (h : Bounded m (k::ks)) :
    0 < k ∧ k ≤ m ∧ Bounded (k-1) ks := by
  obtain ⟨le,t⟩ := List.pairwise_cons.mp h.1
  obtain ⟨pos,lim⟩ := h.2 k List.mem_cons_self
  refine ⟨pos,lim,t,?_⟩
  intro j hj
  have := le j hj
  exact ⟨(h.2 j (List.mem_cons_of_mem _ hj)).1,by omega⟩

theorem bit_length (h : Bounded m ks) : (bits m ks).length = m := by
  induction ks generalizing m with
  | nil => simp [bits]
  | cons k ks ih =>
    obtain ⟨pos,lim,tail⟩ := cons_bound h
    rw [bits,List.length_append,List.length_cons,List.length_replicate,ih tail]
    omega

private theorem zero_ones (k : ℕ) : (List.replicate k false).filter id = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  simp [(List.mem_replicate.mp hx).2]

theorem bit_ones (m : ℕ) (ks : List ℕ) : ones (bits m ks) = ks.length := by
  induction ks generalizing m with
  | nil => simp [ones,bits]
  | cons k ks ih =>
    rw [bits,ones,List.filter_append,zero_ones,List.nil_append]
    simpa [ones] using congrArg Nat.succ (ih (k-1))

theorem bit_select (h : Bounded m ks) (hi : i < ks.length) :
    Slots.select i (bits m ks) = m - ks[i] := by
  induction ks generalizing m i with
  | nil => simp at hi
  | cons k ks ih =>
    obtain ⟨pos,lim,t⟩ := cons_bound h
    rw [bits,Slots.select_zeros]
    cases i with
    | zero => simp [Slots.select]
    | succ i =>
      have ti : i < ks.length := Nat.lt_of_succ_lt_succ hi
      have := (t.2 ks[i] (List.getElem_mem ti)).2
      rw [Slots.select,ih t ti,List.getElem_cons_succ]
      omega

theorem bit_widths (h : Bounded m ks) : widths m (bits m ks) = ks := by
  rw [widths,bit_ones]
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,width,bit_select h hj]
  exact Nat.sub_sub_self (h.2 ks[i] (List.getElem_mem hj)).2

theorem rank_select (xs : List Bool) (hi : i < ones xs) :
    rankBefore xs (Slots.select i xs) = i := by
  induction xs generalizing i with
  | nil => simp [ones] at hi
  | cons b t ih =>
    cases b with
    | false =>
      have good : i < ones t := by simpa [ones] using hi
      simpa [rankBefore,Slots.select,ones] using ih good
    | true =>
      cases i with
      | zero => simp [Slots.select,rankBefore,ones]
      | succ i =>
        have good : i < ones t := by simpa [ones] using hi
        simpa [rankBefore,Slots.select,ones] using congrArg Nat.succ (ih good)

theorem at_rank (h : Bounded m ks) (hi : i < ks.length) :
    rankBefore (bits m ks) (m-ks[i]) = i := by
  rw [← bit_select h hi,rank_select _ (by rw [bit_ones];exact hi)]

theorem unary_member (sorted : ks.Pairwise (· ≤ ·)) (hi : i < ks.length) :
    Slots.select i (Slots.gaps 0 ks) - i = ks[i] := by
  have earlier : ∀ x ∈ ks.take i, x ≤ ks[i] := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take]
    rw [List.length_take] at hj
    exact List.pairwise_iff_getElem.mp sorted j i (by omega) hi (by omega)
  have size : (ks.take i).length = i := by simp [Nat.le_of_lt hi]
  have code := Slots.gap_select (ks.take i) (ks.drop (i+1)) 0 ks[i] (Nat.zero_le _) earlier
  have split := List.take_append_drop i ks
  rw [List.drop_eq_getElem_cons hi] at split
  rw [split,size] at code
  omega

structure Crossings where
  lengths : List Bool
  starts : List Bool

def crossingCode (b m : ℕ) (xs : List Segment) : Crossings :=
  ⟨bits m (xs.map len),Slots.gaps 0 (xs.map (fun x => x.1-b))⟩

def start (b m : ℕ) (code : Crossings) (k : ℕ) :=
  let i := rankBefore code.lengths (m-k)
  b + (Slots.select i code.starts - i)

theorem start_correct {b : ℕ} {xs : List Segment} {a : Segment}
    (bounds : Bounded m (xs.map len))
    (sorted : (xs.map (fun x => x.1-b)).Pairwise (· ≤ ·))
    (mem : a ∈ xs) (lo : b ≤ a.1) :
    start b m (crossingCode b m xs) (len a) = a.1 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  have eq := at_rank bounds (i := i) (by simpa using hi)
  have use := unary_member sorted (i := i) (by simpa using hi)
  rw [List.getElem_map] at eq use
  dsimp only [start,crossingCode]
  rw [eq,use]
  exact Nat.add_sub_of_le lo

end FormalResearch.Discrete.Offset.Search.Local
