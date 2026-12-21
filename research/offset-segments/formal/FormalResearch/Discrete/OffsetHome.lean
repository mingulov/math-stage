import FormalResearch.Discrete.OffsetCrossings
import FormalResearch.Discrete.OffsetDirectory

/-!
# Addresses of crossing owners and their path budget

Descend while both endpoint leaves lie on one side. The first separating
node (or the only leaf) owns the record. For any one unrestricted catalog,
all these paths together use at most one bit per leaf.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Local

variable {b h : ℕ} {a : Segment} {P : ℕ → ℝ}

def route (b : ℕ) (s : Segment) : ℕ → Path
  | 0 => []
  | h+1 =>
    let m := b+2^h
    if s.2 ≤ m then false :: route b s h
    else if m ≤ s.1 then true :: route m s h else []

def address (b h : ℕ) : Path → ℕ × ℕ
  | [] => (b,h)
  | side :: path => if h = 0 then (b,0) else address (if side then b+2^(h-1) else b) (h-1) path

theorem home (lo : b ≤ a.1) (lt : a.1 < a.2) (hi : a.2 ≤ b+2^h) :
    let p := route b a h
    let w := address b h p
    w.2 + p.length = h ∧ b ≤ w.1 ∧ w.1+2^w.2 ≤ b+2^h ∧
      w.1 ≤ a.1 ∧ a.2 ≤ w.1+2^w.2 ∧ (w.2 = 0 ∨ through w.1 w.2 a) := by
  induction h generalizing b with
  | zero => exact ⟨rfl,le_rfl,le_rfl,lo,hi,.inl rfl⟩
  | succ h ih =>
    dsimp only [route]
    by_cases lhs : a.2 ≤ b+2^h
    · simp only [if_pos lhs,address,Nat.succ_ne_zero,Bool.false_eq_true,↓reduceIte,Nat.add_sub_cancel,
        List.length_cons]
      obtain ⟨dep,low,high,x,y,c⟩ := ih lo lhs
      refine ⟨by omega,low,?_,x,y,c⟩
      rw [pow_succ]; omega
    rw [pow_succ] at hi
    by_cases rhs : b+2^h ≤ a.1
    · simp only [if_neg lhs,if_pos rhs,address,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
        List.length_cons]
      obtain ⟨dep,low,high,x,y,c⟩ := ih rhs (by omega)
      refine ⟨by omega,by omega,?_,x,y,c⟩
      rw [pow_succ]; omega
    simp only [if_neg lhs,if_neg rhs,address]
    refine ⟨rfl,le_rfl,le_rfl,lo,?_,.inr ?_⟩
    · rw [pow_succ]; omega
    · simp only [through,middle,Nat.add_sub_cancel]
      omega

def atPath (P : ℕ → ℝ) (b h : ℕ) (p : Path) :=
  let w := address b h p
  crossing P w.1 w.2

def interval (get : Path → Crossings) (b h k : ℕ) (p : Path) : Segment :=
  let w := address b h p
  let i := if w.2 = 0 then w.1 else start w.1 (2^w.2) (get p) k
  (i,i+k)

/-- Decode by the path once, not by recursively decoding other local records. -/
theorem interval_correct (mem : a ∈ winners P b h) :
    interval (atPath P b h) b h (len a) (route b a h) = a := by
  obtain ⟨α,x⟩ := member_iff.mp mem
  have lt := x.2.1.1
  let w := address b h (route b a h)
  obtain ⟨_,lo,hi,left,right,cut⟩ := home x.1 lt x.2.1.2
  have inside : a ∈ winners P w.1 w.2 := member_iff.mpr ⟨α,x.restrict lo hi left right⟩
  have src : (if w.2 = 0 then w.1 else start w.1 (2^w.2) (crossing P w.1 w.2) (len a)) = a.1 := by
    split
    · next eq =>
      change a.2 ≤ w.1+2^w.2 at right
      change w.1 ≤ a.1 at left
      rw [eq,pow_zero] at right
      omega
    · next ne => exact crossing_start inside (cut.resolve_left ne)
  unfold w at src
  dsimp only [interval,atPath]
  rw [src]
  exact Prod.ext rfl (Nat.add_sub_of_le lt.le)

/-- Count one first edge for each nonempty path. -/
private theorem peel (d : Segment → ℕ) (xs : List Segment) :
    (xs.map d).sum =
      let t := xs.filter (fun x => decide (0 < d x))
      t.length + (t.map (fun x => d x - 1)).sum := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    dsimp only at ih ⊢
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    split <;> simp only [decide_eq_true_eq,List.length_cons,List.map_cons,List.sum_cons] at * <;>
      omega

private theorem capacity {xs : List Segment} {m : ℕ} (h : Bounded m (xs.map len)) :
    xs.length ≤ m := by
  have z := List.length_filter_le id (bits m (xs.map len))
  change ones _ ≤ _ at z
  rw [bit_ones,List.length_map,bit_length h] at z
  exact z

/-- After peeling, every remaining length fits in a half-size universe.
Distinct lengths, not distinct intervals of the same length, are essential. -/
theorem path_budget (h : ℕ) (xs : List Segment) (d : Segment → ℕ)
    (bounds : Bounded (2^h) (xs.map len))
    (fit : ∀ a ∈ xs, d a ≤ h ∧ len a ≤ 2^(h - d a)) :
    (xs.map d).sum ≤ 2^h := by
  induction h generalizing xs d with
  | zero =>
    have zero := List.map_congr_left (l := xs) (f := d) (g := fun _ => 0)
      (fun a ha => Nat.eq_zero_of_le_zero (fit a ha).1)
    rw [zero]; simp [List.map_const']
  | succ h ih =>
    let t := xs.filter (fun a => decide (0 < d a))
    have takes (a : Segment) (ha : a ∈ t) :
        d a - 1 ≤ h ∧ len a ≤ 2^(h - (d a - 1)) := by
      obtain ⟨mem,pos⟩ := List.mem_filter.mp ha
      have gt := of_decide_eq_true pos
      obtain ⟨size,fits⟩ := fit a mem
      rw [show h+1-d a = h-(d a-1) by omega] at fits
      exact ⟨by omega,fits⟩
    have low : (t.map len).Sublist (xs.map len) := List.filter_sublist.map len
    have half : Bounded (2^h) (t.map len) := by
      refine ⟨bounds.1.sublist low,?_⟩
      intro k hk
      refine ⟨(bounds.2 _ (low.subset hk)).1,?_⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
      exact (takes a ha).2.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    rw [peel,pow_succ]
    exact (Nat.add_le_add (capacity half) (ih t _ half takes)).trans (by omega)

theorem route_size (P : ℕ → ℝ) (b h : ℕ) :
    ((winners P b h).map (fun a => (route b a h).length)).sum ≤ 2^h := by
  apply path_budget _ _ _ (lengths P b h)
  intro x mem
  obtain ⟨_,lo,⟨lt,hi⟩,_⟩ := member_iff.mp mem
  obtain ⟨size,_,_,left,right,_⟩ := home lo lt hi
  refine ⟨by omega,?_⟩
  rw [← Nat.eq_sub_of_add_eq size]
  unfold len
  omega

end FormalResearch.Discrete.Offset.Search.Local
