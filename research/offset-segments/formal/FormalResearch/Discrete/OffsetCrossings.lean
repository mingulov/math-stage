import FormalResearch.Discrete.OffsetLines

/-!
# Crossing catalogs at the lowest common ancestor

Every unrestricted record is a canonical winner at some price. Restricting
to a smaller dyadic block that contains it preserves that winner at the
same price. Therefore a record crossing the center of the smaller block can
be located by its length alone among that block's crossing records.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Local

variable {P : ℕ → ℝ} {a c : Segment} {b h : ℕ} {α : ℝ}

def global (b : ℕ) (s : Segment) : Segment := (s.1+b,s.2+b)

theorem len_global (b : ℕ) (s : Segment) : len (global b s) = len s := by
  simp only [len,global]; omega

def unrestrictedIndex (P : ℕ → ℝ) (b h : ℕ) :=
  (buildBlock P b (b+2^h)).opt

def winners (P : ℕ → ℝ) (b h : ℕ) :=
  (entries (unrestrictedIndex P b h)).map (global b)

theorem unique {r : ℕ} (x : LocalLeader P α b r a) (y : LocalLeader P α b r c) :
    a = c := by
  have p := x.2.2 c y.1 y.2.1
  have q := y.2.2 a x.1 x.2.1
  have v := le_antisymm p.ge q.ge
  have k := le_antisymm (p.short v) (q.short v.symm)
  have st := le_antisymm (p.first v k) (q.first v.symm k.symm)
  have aa := x.2.1.1
  have cc := y.2.1.1
  apply Prod.ext st
  unfold len at k
  omega

theorem member_iff :
    a ∈ winners P b h ↔ ∃ α, LocalLeader P α b (b+2^h) a := by
  have pos : b < b+2^h := Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
  have g : Good (unrestrictedIndex P b h) := (sound_block P pos).2.2
  constructor
  · intro mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    obtain ⟨α,hit⟩ := attained g hx
    rw [← hit]
    exact ⟨α,(block_correct P α pos).2.2⟩
  rintro ⟨α,hit⟩
  refine List.mem_map.mpr ⟨_,present g α,?_⟩
  exact unique (block_correct P α pos).2.2 hit

theorem lengths (P : ℕ → ℝ) (b h : ℕ) :
    Bounded (2^h) ((winners P b h).map len) := by
  have pos : b < b+2^h := Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
  rw [Bounded,List.pairwise_map,List.forall_mem_map]
  constructor
  · rw [winners,List.pairwise_map]
    simp only [len_global]
    exact decreasing (sound_block P pos).2.2
  intro x hx
  obtain ⟨_,lo,⟨lt,hi⟩,_⟩ := member_iff.mp hx
  unfold len
  omega

def middle (b h : ℕ) := b + 2^(h-1)

def through (b h : ℕ) (a : Segment) :=
  a.1 < middle b h ∧ middle b h < a.2

instance (b h : ℕ) (a : Segment) : Decidable (through b h a) := by
  unfold through; infer_instance

def central (P : ℕ → ℝ) (b h : ℕ) :=
  (winners P b h).filter (fun a => decide (through b h a))

theorem central_bound (P : ℕ → ℝ) (b h : ℕ) :
    Bounded (2^h) ((central P b h).map len) := by
  have small : ((central P b h).map len).Sublist ((winners P b h).map len) :=
    List.filter_sublist.map len
  exact ⟨(lengths P b h).1.sublist small,fun k hk =>
    (lengths P b h).2 k (small.subset hk)⟩

theorem starts_ordered (P : ℕ → ℝ) (b h : ℕ) :
    ((central P b h).map (fun x => x.1-b)).Pairwise (· ≤ ·) := by
  have cut {a : Segment} (ha : a ∈ central P b h) :
      (∃ α, LocalLeader P α b (b+2^h) a) ∧ through b h a :=
    ⟨member_iff.mp (List.mem_filter.mp ha).1, of_decide_eq_true (List.mem_filter.mp ha).2⟩
  have dec := List.pairwise_map.mp (central_bound P b h).1
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ dec
  intro a c ha hc lt
  obtain ⟨⟨α,x⟩,lo,hi⟩ := cut ha
  obtain ⟨⟨β,y⟩,l,r⟩ := cut hc
  exact Nat.sub_le_sub_right (x.crossing_order y lo hi l r lt).1 b

def crossing (P : ℕ → ℝ) (b h : ℕ) :=
  crossingCode b (2^h) (central P b h)

theorem crossing_start (mem : a ∈ winners P b h) (cut : through b h a) :
    start b (2^h) (crossing P b h) (len a) = a.1 := by
  obtain ⟨_,hit⟩ := member_iff.mp mem
  exact start_correct (central_bound P b h) (starts_ordered P b h)
    (List.mem_filter.mpr ⟨mem,decide_eq_true cut⟩) hit.1

theorem crossing_storage (P : ℕ → ℝ) (b h : ℕ) :
    let c := crossing P b h
    c.lengths.length = 2^h ∧ c.starts.length ≤ 2*2^h := by
  have lim : ∀ i ∈ (central P b h).map (fun x => x.1-b), i ≤ 2^h := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,_,⟨lt,hi⟩,_⟩ := member_iff.mp (List.mem_filter.mp hx).1
    omega
  have n := Slots.gap_size _ 0 _ (Nat.zero_le _) lim
  rw [List.length_map] at n
  have bound := central_bound P b h
  have m := List.length_filter_le id (bits (2^h) ((central P b h).map len))
  change ones _ ≤ _ at m
  rw [bit_ones,List.length_map,bit_length bound] at m
  refine ⟨bit_length bound,?_⟩
  dsimp only [crossing,crossingCode]
  omega

end FormalResearch.Discrete.Offset.Search.Local
