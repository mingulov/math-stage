import FormalResearch.Discrete.OffsetWordFields

/-!
# Constant-probe select directory

A group consists of b² consecutive ones and a subgroup of b consecutive
ones, allowing a shorter last group. The span ends just BEFORE the next
group starts; missing ordinals select the end of the bitvector. Hence
spans telescope, including all gaps. Within a short group a subgroup of
span > b² has its own bucket indexed by its start divided by b²: two
such starts are too far apart to collide. Each bucket holds one packet.
-/

namespace FormalResearch.Discrete.Offset.Search.Words
open Slots Local

variable {b : ℕ}

theorem block_pos (hb : 0 < b) : 0 < block b := Nat.mul_pos hb hb

/-- Position relative to a group's start, including a final boundary. -/
def rel (xs : List Bool) (start i : ℕ) := select (start+i) xs - select start xs

theorem rel_mono (xs : List Bool) (s : ℕ) {i j : ℕ} (h : i ≤ j) :
    rel xs s i ≤ rel xs s j :=
  Nat.sub_le_sub_right (sel_mono xs (Nat.add_le_add_left h s)) _

theorem rel_eq (xs : List Bool) (s i : ℕ) :
    select s xs + rel xs s i = select (s+i) xs :=
  Nat.add_sub_of_le (sel_mono xs (by omega))

def longAt (b : ℕ) (xs : List Bool) (s j : ℕ) : Prop :=
  rel xs s (b*j) + block b < rel xs s (b*(j+1))

instance (xs : List Bool) (s j : ℕ) : Decidable (longAt b xs s j) :=
  inferInstanceAs (Decidable (_ + _ < _ : Prop))

def bucket (b : ℕ) (xs : List Bool) (s j : ℕ) := rel xs s (b*j) / block b

theorem separated (hb : 0 < b) (xs : List Bool) (s : ℕ) {i j : ℕ}
    (lt : i < j) (wide : longAt b xs s i) :
    bucket b xs s i < bucket b xs s j := by
  have monotone := rel_mono xs s (Nat.mul_le_mul_left b lt)
  have plus := Nat.div_le_div_right (Nat.le_trans (le_of_lt wide) monotone) (c := block b)
  rw [Nat.add_div_right _ (block_pos hb)] at plus
  exact plus

/-- Construction only. This finite enumeration is a specification of
the collision-free scatter, not a linear-time implementation of it. -/
def owner (b : ℕ) (xs : List Bool) (s q : ℕ) :=
  ((List.range b).find? fun j => decide (longAt b xs s j ∧ bucket b xs s j = q)).getD 0

theorem owner_eq (hb : 0 < b) (xs : List Bool) (s j : ℕ)
    (hj : j < b) (wide : longAt b xs s j) :
    owner b xs s (bucket b xs s j) = j := by
  unfold owner
  let pred := fun i => decide (longAt b xs s i ∧ bucket b xs s i = bucket b xs s j)
  change ((List.range b).find? pred).getD 0 = j
  cases h : (List.range b).find? pred with
  | none =>
    have := List.find?_eq_none.mp h j (List.mem_range.mpr hj)
    simp [pred,wide] at this
  | some i =>
    have found : pred i = true := List.find?_some h
    simp only [pred,decide_eq_true_eq] at found
    have ok := found
    rcases Nat.lt_trichotomy i j with ij|ij|ij
    · have := separated hb xs s ij ok.1
      exact False.elim ((ne_of_lt this) ok.2)
    · exact ij
    · have := separated hb xs s ij wide
      exact False.elim ((ne_of_lt this) ok.2.symm)

inductive Group (b : ℕ) where
  | wide (positions : Array ℕ)
  | small (base : ℕ) (heads : Packet b) (pool : Array (Packet b))

def group (b : ℕ) (xs : List Bool) (s : ℕ) : Group b :=
  let w := block b
  let span := rel xs s w
  if w*w < span then .wide (cells w fun i => select (s+i) xs)
  else
    let offsets := packet b (fun j => rel xs s (b*j))
    let extras := cells (span/w + 1) fun q =>
      let j := owner b xs s q
      packet b (fun k => rel xs s (b*j+k))
    .small (select s xs) offsets extras

def Group.lookup (a : Raw (block b)) (i : ℕ) : Group b → ℕ
  | .wide ps => fetch ps i 0
  | .small base heads pool =>
    let j := i/b
    let u := readPacket heads j
    let v := readPacket heads (j+1)
    if u + block b < v then
      base + readPacket (b:=b) (fetch pool (u / block b) 0) (i%b)
    else
      base + u + select (i%b) (a.window (base+u) (v-u))

theorem lookup_group (hb : 0 < b) (xs : List Bool) (s i : ℕ) (hi : i < block b) :
    (group b xs s).lookup (raw (block b) xs) i = select (s+i) xs := by
  have hw := block_pos hb
  let j := i/b
  have hj : j < b := (Nat.div_lt_iff_lt_mul hb).mpr hi
  have eq : b*j + i%b = i := Nat.div_add_mod i b
  have rem := Nat.mod_lt i hb
  have lim : b*(j+1) ≤ block b := Nat.mul_le_mul_left b hj
  unfold group
  dsimp only
  split
  · rw [Group.lookup,fetch_cells _ _ hi]
  · next small =>
    have fits (k : ℕ) (hk : k ≤ b) : rel xs s (b*k) ≤ block b * block b :=
      (rel_mono xs s (Nat.mul_le_mul_left b hk)).trans (le_of_not_gt small)
    simp only [Group.lookup]
    rw [read_packet hb (fun k => rel xs s (b*k)) hj.le (fits _ hj.le),
      read_packet hb (fun k => rel xs s (b*k)) hj (fits _ hj)]
    split
    · next long =>
      have bound : rel xs s (b*j) / block b < rel xs s (block b) / block b + 1 :=
        Nat.lt_succ_of_le (Nat.div_le_div_right (rel_mono xs s (Nat.mul_le_mul_left b hj.le)))
      have own := owner_eq hb xs s j hj long
      simp only [bucket] at own
      rw [fetch_cells _ _ bound]
      rw [own,read_packet hb (fun k => rel xs s (b*j+k)) rem.le (by
        rw [eq]
        exact (rel_mono xs s hi.le).trans (le_of_not_gt small)),eq,rel_eq]
    · next short =>
      rw [rel_eq]
      change ¬ rel xs s (b*j) + block b < rel xs s (b*(j+1)) at short
      have right := rel_eq xs s (b*(j+1))
      have left := rel_eq xs s (b*j)
      have diff : rel xs s (b*(j+1)) - rel xs s (b*j) =
          select (s+b*(j+1)) xs - select (s+b*j) xs := by omega
      have idx : s+b*j+i%b = s+i := by omega
      have le : s+b*j+i%b ≤ s+b*(j+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      rw [diff,sel_window hw _ _ _ _ (sel_mono xs le) (by rw [← diff]; omega),idx]

end FormalResearch.Discrete.Offset.Search.Words
