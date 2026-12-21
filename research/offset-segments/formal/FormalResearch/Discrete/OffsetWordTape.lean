import FormalResearch.Discrete.OffsetWordGroups

/-!
# The cost of the stored arrays, including sparse exceptions

w=b². Each counted cell holds a bounded position, w raw bits or one
packet (≤ 8w bits). A group header is charged five cells; a tape
is charged eight for its two scalar lengths and three array handles
(pointer and length). Counts cover all allocated array entries in the
representation, not extra capacity of a particular dynamic allocator.
-/

namespace FormalResearch.Discrete.Offset.Search.Words
open Local Slots

variable {b : ℕ}

def Group.cost : Group b → ℕ
  | .wide ps => 5 + ps.size
  | .small _ _ pool => 5 + pool.size

theorem group_cost (xs : List Bool) (b s : ℕ) :
    block b * (group b xs s).cost ≤ rel xs s (block b) + 6*block b := by
  unfold group
  dsimp only
  split
  · simp only [Group.cost,cells_size,Nat.mul_add,Nat.mul_comm (block b) 5]; omega
  · have := Nat.mul_div_le (rel xs s (block b)) (block b)
    simp only [Group.cost,cells_size,Nat.mul_add,Nat.mul_one,Nat.mul_comm (block b) 5]
    omega

structure Tape (b : ℕ) where
  data : Raw (block b)
  count : ℕ
  groups : Array (Group b)

def pack (b : ℕ) (xs : List Bool) : Tape b :=
  let w := block b
  ⟨raw w xs,ones xs,cells (ones xs / w + 1) (fun j => group b xs (w*j))⟩

def Tape.sel (a : Tape b) (i : ℕ) :=
  if i < a.count then
    let w := block b
    (fetch a.groups (i/w) (.wide #[])).lookup a.data (i%w)
  else a.data.size

theorem select_correct (hb : 0 < b) (xs : List Bool) (i : ℕ) :
    (pack b xs).sel i = select i xs := by
  rw [Tape.sel]
  split
  · next valid =>
    change i < ones xs at valid
    simp only [pack]
    have ok : i/block b < ones xs / block b + 1 :=
      Nat.lt_succ_of_le (Nat.div_le_div_right valid.le)
    rw [fetch_cells _ _ ok,lookup_group hb _ _ _ (Nat.mod_lt i (block_pos hb)),Nat.div_add_mod]
  · next valid => exact (sel_end xs i (le_of_not_gt valid)).symm

def groupCosts (a : Array (Group b)) (n : ℕ) :=
  ((List.range n).map fun i => (fetch a i (.wide #[])).cost).sum

def Tape.cost (a : Tape b) :=
  8 + a.data.words.size + a.data.ranks.size + groupCosts a.groups a.groups.size

theorem groups_cost (xs : List Bool) (b n : ℕ) (hi : n ≤ (pack b xs).groups.size) :
    block b * groupCosts (pack b xs).groups n ≤
      select (block b*n) xs + 6*(block b*n) := by
  induction n with
  | zero => simp [groupCosts]
  | succ n ih =>
    have prev := ih (by omega)
    have step := group_cost xs b (block b*n)
    have inc := rel_eq xs (block b*n) (block b)
    have add : groupCosts (pack b xs).groups (n+1) =
        groupCosts (pack b xs).groups n + (group b xs (block b*n)).cost := by
      have valid : n < ones xs / block b + 1 := by simp only [pack,cells_size] at hi; omega
      simp only [groupCosts,List.range_succ,List.map_append,List.map_singleton,List.sum_append,
        List.sum_singleton,pack,fetch_cells _ _ valid]
    rw [add,Nat.mul_add,Nat.mul_succ]
    omega

theorem tape_cost (b : ℕ) (xs : List Bool) :
    block b * (pack b xs).cost ≤ 9 * xs.length + 16 * block b := by
  have q := groups_cost xs b _ (le_refl (pack b xs).groups.size)
  have length := sel_le xs (block b*(pack b xs).groups.size)
  have z : ones xs ≤ xs.length := List.length_filter_le _ _
  have g : block b * (pack b xs).groups.size ≤ xs.length + block b := by
    simp only [pack,cells_size,Nat.mul_succ]
    have := Nat.mul_div_le (ones xs) (block b)
    omega
  have data : block b * (pack b xs).data.words.size ≤ xs.length + block b := by
    simp only [pack,raw,cells_size,Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have same : (pack b xs).data.ranks.size = (pack b xs).data.words.size := by
    simp only [pack,raw,cells_size]
  simp only [Tape.cost,Nat.mul_add,same,Nat.mul_comm (block b) 8]
  omega

/-- b² tracks h+1 up to a constant; no parameter supplied by a caller. -/
def param (h : ℕ) := h.sqrt+1

theorem widths (h : ℕ) :
    0 < param h ∧ h+1 ≤ block (param h) ∧ block (param h) ≤ 4*(h+1) := by
  have a := Nat.sqrt_le h
  have b := Nat.lt_succ_sqrt h
  have c : h.sqrt ≤ h := by
    cases t : h.sqrt with
    | zero => omega
    | succ k =>
      rw [t,Nat.succ_mul] at a
      omega
  simp only [param,block,Nat.succ_mul,Nat.mul_succ] at *
  omega

end FormalResearch.Discrete.Offset.Search.Words
