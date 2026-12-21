import FormalResearch.Discrete.OffsetLines

/-!
# Single-record access without expanding a local catalog

The interface Tape describes the number of records and an accessor for
one interval at an ordinal. It is not a stored function field. One witness
retrieves a winner and two adjacent witnesses recover a finite price.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Direct

open Local

structure Tape where
  count : ℕ
  fetch : ℕ → Segment

def entry (v : Index) (i : ℕ) := (entries v)[i]?.getD (0,0)

def Agrees (t : Tape) (v : Index) :=
  t.count = (entries v).length ∧ ∀ i, i < t.count → t.fetch i = entry v i

def Tape.price (t : Tape) (P : ℕ → ℝ) (i : ℕ) : Option ℝ :=
  if i = 0 ∨ t.count ≤ i then none else some (cross P (t.fetch (i-1)) (t.fetch i))

def Tape.chosen (t : Tape) (k : ℕ) :=
  let n := t.count-1
  let j := t.count-k
  t.fetch (if j < n then n-j else 0)

variable {v : Index} {P : ℕ → ℝ} {q : Stair} {t : Tape}

theorem count_entries (v : Index) : (entries v).length = v.changes.size+1 := by
  simp [entries]

theorem count_keys (v : Index) (s : Source) : (keys s v).length = (entries v).length := by
  simp [keys,entries]

theorem choose_correct (h : Agrees t v) (k : ℕ) : t.chosen k = read v k := by
  have n := h.1.trans (count_entries v)
  unfold Tape.chosen read
  simp only [n,Nat.add_sub_cancel]
  by_cases inArr : v.changes.size+1-k < v.changes.size
  · rw [if_pos inArr,h.2 _ (by omega),entry,entries]
    generalize ej : v.changes.size+1-k = j at *
    rw [show v.changes.size-j = (v.changes.size-j-1)+1 by omega,
      List.getElem?_cons_succ,List.getElem?_map,
      List.getElem?_reverse' (j:=j) (by simp; omega),Array.getElem?_toList,
      Array.getElem?_eq_getElem inArr]
    rfl
  · rw [if_neg inArr,h.2 _ (by omega),Array.getElem?_eq_none (le_of_not_gt inArr)]
    rfl

private theorem top_entry (q : Stair) :
    entry q.pack ((entries q.pack).length-1) = q.top := by
  cases q with
  | base => rfl
  | step q x k =>
    rw [entry,entry_step,List.length_append,List.length_singleton,Nat.add_sub_cancel,
      List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl

private theorem keys_step (q : Stair) (s : Segment) (t : ℝ) (ty : Source) :
    keys ty (q.step s t).pack = keys ty q.pack ++ [⟨some t,0,ty⟩] := by
  simp [keys,Stair.changes,Stair.pack]

private theorem true_price (well : Well P q) (ty : Source) (i : ℕ)
    (pos : 0 < i) (hi : i < (entries q.pack).length) :
    ((keys ty q.pack)[i]?).bind Key.price =
      some (cross P (entry q.pack (i-1)) (entry q.pack i)) := by
  induction well with
  | base => simp [entries,Stair.pack,Stair.changes] at hi; omega
  | @step q x w short later ih =>
    rw [entry_step,List.length_append,List.length_singleton] at hi
    rw [keys_step]
    by_cases earlier : i < (entries q.pack).length
    · have h : i < (keys ty q.pack).length := (count_keys q.pack ty).symm ▸ earlier
      rw [List.getElem?_append_left h,ih earlier,entry,entry,entry,entry,entry_step,
        List.getElem?_append_left (show i-1 < (entries q.pack).length by omega),
        List.getElem?_append_left earlier]
    have eq : i = (entries q.pack).length := by omega
    subst i
    rw [List.getElem?_append_right (le_of_eq (count_keys q.pack ty)),count_keys,Nat.sub_self]
    rw [entry,entry,entry_step,List.getElem?_append_left (show
        (entries q.pack).length-1 < (entries q.pack).length by omega),
      List.getElem?_append_right le_rfl,Nat.sub_self]
    have e := top_entry q
    unfold entry at e
    rw [e]
    rfl

theorem price_correct (h : Agrees t v) (well : Well P q) (eq : v = q.pack)
    (ty : Source) (i : ℕ) :
    t.price P i = ((keys ty v)[i]?).bind Key.price := by
  subst v
  unfold Tape.price
  split
  · next ri =>
    rcases ri with rfl | far
    · rfl
    · rw [List.getElem?_eq_none (by rw [count_keys,← h.1];exact far)]
      rfl
  · next valid =>
    have n := h.1
    rw [h.2 _ (by omega),h.2 _ (by omega),true_price well ty i (by omega) (by omega)]

end FormalResearch.Discrete.Offset.Search.Direct
