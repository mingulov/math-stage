import FormalResearch.Discrete.OffsetBuckets
import Mathlib.Tactic.Linarith

/-!
# Measured upper-envelope construction

The newest active line is at the top. Its activation belongs to the new
(shorter) line, not the previous one. Popping at equality discards lines
that would otherwise appear only at a single tied offset.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset

variable {P : ℕ → ℝ} {x y z : Segment} {α t : ℝ} {xs : List Segment}

def cross (P : ℕ → ℝ) (x y : Segment) : ℝ :=
  (value P 0 x - value P 0 y) / ((len x : ℝ) - (len y : ℝ))

theorem cross_iff (P : ℕ → ℝ) (α : ℝ) (h : len y < len x) :
    value P α x ≤ value P α y ↔ cross P x y ≤ α := by
  have pos : (0 : ℝ) < (len x : ℝ) - (len y : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr h)
  have line (s : Segment) : value P α s = value P 0 s - α * (len s : ℝ) := by
    simp [value,score,len]
  rw [cross, div_le_iff₀ pos, mul_sub, line x, line y]
  constructor <;> intro he <;> linarith

inductive Stair where
  | base (line : Segment)
  | step (prev : Stair) (line : Segment) (activation : ℝ)

def Stair.top : Stair → Segment
  | .base x | .step _ x _ => x

def Stair.height : Stair → ℕ
  | .base _ => 1
  | .step prev _ _ => prev.height + 1

/-- Strictly after the current activation, with no restriction on the base. -/
def Stair.Before : Stair → ℝ → Prop
  | .base _, _ => True
  | .step _ _ t, α => t < α

def Stair.winner (α : ℝ) : Stair → Segment
  | .base x => x
  | .step prev x t => if t ≤ α then x else prev.winner α

inductive Well (P : ℕ → ℝ) : Stair → Prop where
  | base (x : Segment) : Well P (.base x)
  | step {prev : Stair} {x : Segment} (h : Well P prev) (short : len x < len prev.top)
      (later : prev.Before (cross P prev.top x)) :
      Well P (.step prev x (cross P prev.top x))

variable {q : Stair}

theorem Stair.active (h : q.Before t) (ha : t ≤ α) : q.winner α = q.top := by
  cases q with
  | base => rfl
  | step prev x u =>
    have hu : u < t := h
    exact if_pos (hu.le.trans ha)

theorem Well.winner_bound (h : Well P q) (α : ℝ) :
    value P α q.top ≤ value P α (q.winner α) ∧ len q.top ≤ len (q.winner α) := by
  induction h with
  | base => exact ⟨le_rfl,le_rfl⟩
  | @step p x h short later ih =>
    rw [Stair.winner, Stair.top]
    split
    · exact ⟨le_rfl,le_rfl⟩
    · next g =>
        have lt := lt_of_not_ge (mt (cross_iff P α short).mp g)
        exact ⟨lt.le.trans ih.1,short.le.trans ih.2⟩

/-- Pop while the new crossing would not be strictly later. -/
def addLine (P : ℕ → ℝ) (y : Segment) : Stair → Stair × ℕ
  | .base x => (.step (.base x) y (cross P x y),1)
  | .step prev x t =>
    let u := cross P x y
    if u ≤ t then
      let p := addLine P y prev
      (p.1,p.2+1)
    else (.step (.step prev x t) y u,1)

/-- The stack extension actually implements pointwise comparison to the old
envelope, not merely comparison to the immediately preceding line. -/
theorem Well.addLine_correct (h : Well P q) (hy : len y < len q.top) :
    let p := addLine P y q
    Well P p.1 ∧ p.1.top = y ∧
      p.2 + p.1.height = q.height + 2 ∧
      ∀ α, p.1.winner α = if value P α (q.winner α) ≤ value P α y then y else q.winner α := by
  induction h with
  | base x =>
    change len y < len x at hy
    refine ⟨.step (.base x) hy trivial,rfl,rfl,?_⟩
    intro α
    simp only [addLine,Stair.winner,cross_iff P α hy]
  | @step prev x h short later ih =>
    change len y < len x at hy
    simp only [addLine]
    split
    · next pop =>
        obtain ⟨w,top,cost,sem⟩ := ih (hy.trans short)
        refine ⟨w,top,?_,?_⟩
        · simp only [Stair.height]
          omega
        · intro α
          rw [sem,Stair.winner]
          by_cases past : cross P prev.top x ≤ α
          ·   rw [if_pos past, Stair.active later past]
              have h₁ := (cross_iff P α short).mpr past
              have h₂ := (cross_iff P α hy).mpr (pop.trans past)
              rw [if_pos (h₁.trans h₂),if_pos h₂]
          · rw [if_neg past]
    · next keep =>
        have old := Well.step h short later
        refine ⟨.step old hy (lt_of_not_ge keep),rfl,?_,?_⟩
        · simp only [Stair.height]
          omega
        · intro α
          rw [Stair.winner]
          split
          · next past =>
              rw [Stair.active (q := .step prev x (cross P prev.top x)) (lt_of_not_ge keep) past,
                Stair.top, if_pos ((cross_iff P α hy).mpr past)]
          · next future =>
              have ht := (old.winner_bound α).1
              have gt := lt_of_not_ge (mt (cross_iff P α hy).mp future)
              rw [if_neg (not_le_of_gt (gt.trans_le ht))]

/-- Once a line is shorter than the top, it is shorter than every current
winner. Hence it wins all score ties, regardless of starting position. -/
theorem Well.addLine_pref (h : Well P q) (hy : len y < len q.top) (α : ℝ) :
    let u := (addLine P y q).1.winner α
    (u = q.winner α ∨ u = y) ∧ Prefer P α u (q.winner α) ∧ Prefer P α u y := by
  have lt := hy.trans_le (h.winner_bound α).2
  simp only [(h.addLine_correct hy).2.2.2 α]
  split
  · next le =>
      exact ⟨.inr rfl,⟨le,fun _ => lt.le,fun _ e => (lt.ne e).elim⟩,Prefer.refl _ _ _⟩
  · next g =>
      have gt := lt_of_not_ge g
      exact ⟨.inl rfl,Prefer.refl _ _ _,⟨gt.le,fun e => (gt.ne e).elim,fun e => (gt.ne e).elim⟩⟩

def finish (P : ℕ → ℝ) (q : Stair) : List Segment → Stair × ℕ
  | [] => (q,0)
  | y::ys =>
    let p := addLine P y q
    let r := finish P p.1 ys
    (r.1,p.2+r.2)

theorem finish_correct (h : Well P q) (short : ∀ y ∈ xs, len y < len q.top)
    (sorted : Descending xs) :
    let p := finish P q xs
    Well P p.1 ∧ p.2 + p.1.height = q.height + 2 * xs.length ∧
      ∀ α, let z := p.1.winner α
        (z = q.winner α ∨ z ∈ xs) ∧ Prefer P α z (q.winner α) ∧
          ∀ y ∈ xs, Prefer P α z y := by
  induction xs generalizing q with
  | nil =>
    simp only [finish,List.length_nil,mul_zero,add_zero,zero_add]
    exact ⟨h,trivial,fun _ => ⟨.inl trivial,Prefer.refl _ _ _,fun _ he => by contradiction⟩⟩
  | cons y ys ih =>
    obtain ⟨lt,desc⟩ := List.pairwise_cons.mp sorted
    have hy := short y (by simp)
    obtain ⟨well,top,cost,_⟩ := h.addLine_correct hy
    obtain ⟨final,work,sem⟩ := ih well (by rw [top]; exact lt) desc
    simp only [finish,List.length_cons]
    refine ⟨final,by omega,?_⟩
    intro α
    obtain ⟨old,dom₁,dom₂⟩ := h.addLine_pref hy α
    obtain ⟨src,dom₃,tail⟩ := sem α
    refine ⟨?_,dom₃.trans dom₁,?_⟩
    · rw [List.mem_cons]
      exact src.elim (fun e => old.elim (fun a => .inl (e.trans a))
        (fun a => .inr (.inl (e.trans a)))) (fun e => .inr (.inr e))
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact dom₃.trans dom₂
      · exact tail _ hz

/-- Preprocess the already sorted lines. The empty branch is unreachable on
a nonempty input, as `lines_correct` proves. -/
def envelope (P : ℕ → ℝ) : List Segment → Stair × ℕ
  | [] => (.base (0,0),0)
  | x::xs => finish P (.base x) xs

theorem envelope_correct (P : ℕ → ℝ) (xs : List Segment) (hne : xs ≠ [])
    (sorted : Descending xs) :
    let p := envelope P xs
    Well P p.1 ∧ p.2 + p.1.height = 2*xs.length-1 ∧
      ∀ α, p.1.winner α ∈ xs ∧ ∀ y ∈ xs, Prefer P α (p.1.winner α) y := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨lt,desc⟩ := List.pairwise_cons.mp sorted
    obtain ⟨well,cost,sem⟩ := finish_correct (.base (P := P) x) lt desc
    simp only [envelope,List.length_cons]
    simp only [Stair.height] at cost
    refine ⟨well,by omega,?_⟩
    intro α
    obtain ⟨old,pref,tail⟩ := sem α
    refine ⟨List.mem_cons.mpr old,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact pref
    · exact tail _ hy

/-- The ordered staircase simultaneously answers all offsets with a canonical optimum. -/
theorem all_offsets_envelope (P : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    let p := envelope P (lines P n)
    Well P p.1 ∧ p.2 + p.1.height ≤ 2*n-1 ∧
      ∀ α, Leader P α n (p.1.winner α) := by
  obtain ⟨hne,size,desc,valid,lead⟩ := lines_correct P n hn
  obtain ⟨well,cost,sem⟩ := envelope_correct P (lines P n) hne desc
  refine ⟨well,by omega,?_⟩
  intro α
  obtain ⟨m,dom⟩ := sem α
  obtain ⟨y,hy,best⟩ := lead α
  exact ⟨valid _ m,fun z hz => (dom y hy).trans (best.2 z hz)⟩

end FormalResearch.Discrete.Offset
