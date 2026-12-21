import FormalResearch.Discrete.OffsetSlots
import FormalResearch.Discrete.OffsetCover

/-!
# Fractional cascading on explicit keys: one search and two probes per edge

A key is a real or the initial sentinel.  A source label is local to the node;
a promoted item acquires a new label but keeps its price.  Masks and select are
logical Boolean lists.  This file proves the actual pair choice, mask,
select and two successor probes correct, including equal keys.  It does not
assume that a bridge is given or that a proposed search position is correct.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search

inductive Source where
  | pre | suf | opt | left | right
  deriving DecidableEq

structure Key where
  price : Option ℝ
  depth : ℕ
  src : Source

def passed (α : ℝ) (x : Key) : Bool :=
  match x.price with
  | none => true
  | some t => decide (t ≤ α)

/-- Exact prefix length, used as the specification, not the query algorithm. -/
def hits (α : ℝ) (xs : List Key) : ℕ := (xs.filter (passed α)).length

def Mono (xs : List Key) :=
  xs.Pairwise (fun a b => ∀ α, passed α b = true → passed α a = true)

variable {α : ℝ} {a b : Key} {xs : List Key}

theorem hits_cons (α : ℝ) (a : Key) (xs : List Key) :
    hits α (a::xs) = hits α xs + if passed α a then 1 else 0 := by
  cases h : passed α a <;> simp [hits, h]

theorem hits_bound (α : ℝ) (xs : List Key) : hits α xs ≤ xs.length :=
  List.length_filter_le _ _

theorem none_left (h : Mono (a::xs)) (fail : passed α a = false) :
    xs.filter (passed α) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro b mem good
  have := (List.pairwise_cons.mp h).1 b mem α good
  simp [fail] at this

theorem take_hits (h : Mono xs) (α : ℝ) :
    xs.take (hits α xs) = xs.filter (passed α) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [hits_cons]
    cases test : passed α a with
    | false =>
      have z := none_left h test
      have n : hits α xs = 0 := by simp [hits,z]
      simp [n,test,z]
    | true => simp [test,ih (List.pairwise_cons.mp h).2]

/-- End-of-list is a failed probe, unlike the initial sentinel. -/
def probe (α : ℝ) (xs : List Key) (i : ℕ) : Bool :=
  (xs[i]?.map (passed α)).getD false

theorem probe_iff (h : Mono xs) (α : ℝ) (i : ℕ) :
    probe α xs i = true ↔ i < hits α xs := by
  induction xs generalizing i with
  | nil => simp [probe,hits]
  | cons a t ih =>
    rw [hits_cons]
    cases test : passed α a with
    | false =>
      have z := none_left h test
      have n : hits α t = 0 := by simp [hits,z]
      cases i with
      | zero => simp [probe,n,test]
      | succ i =>
        change probe α t i = true ↔ _
        rw [ih (List.pairwise_cons.mp h).2]
        simp [n]
    | true =>
      cases i with
      | zero => simp [probe,test]
      | succ i =>
        change probe α t i = true ↔ _
        rw [ih (List.pairwise_cons.mp h).2]
        simp

/-- Root upper-bound search by fuel. -/
def seek (α : ℝ) (xs : List Key) (l r : ℕ) : ℕ → ℕ
  | 0 => l
  | f+1 =>
    if l < r then
      let m := (l+r)/2
      if probe α xs m then seek α xs (m+1) r f else seek α xs l m f
    else l

theorem seek_correct (h : Mono xs) (α : ℝ) {l r fuel : ℕ}
    (lo : l ≤ hits α xs) (hi : hits α xs ≤ r) (size : r-l < 2^fuel) :
    seek α xs l r fuel = hits α xs := by
  induction fuel generalizing l r with
  | zero => rw [seek]; rw [pow_zero] at size; omega
  | succ f ih =>
    rw [seek]
    rw [pow_succ] at size
    split
    · simp only
      split
      · next good =>
        have := (probe_iff h α _).mp good
        apply ih <;> omega
      · next bad =>
        have := mt (probe_iff h α _).mpr bad
        apply ih <;> omega
    · omega

def rootCount (α : ℝ) (xs : List Key) :=
  seek α xs 0 xs.length (xs.length.log2+1)

theorem root_correct (h : Mono xs) (α : ℝ) :
    rootCount α xs = hits α xs :=
  seek_correct h α (Nat.zero_le _) (hits_bound α xs)
    (by simpa using Nat.lt_log2_self (n := xs.length))

def chosen : List Key → List Key
  | [] => []
  | [_] => []
  | a::b::t => (if a.depth ≤ b.depth then a else b) :: chosen t

def mask : List Key → List Bool
  | [] => []
  | [_] => [false]
  | a::b::t =>
    let f := decide (a.depth ≤ b.depth)
    f :: (!f) :: mask t

/-- Position just after the selected one, or the start when there was none. -/
def after : ℕ → List Bool → ℕ
  | 0, _ => 0
  | s+1, ms => Slots.select s ms + 1

private theorem after_pair (a b : Key) (t : List Key) (s : ℕ) :
    after (s+1) (mask (a::b::t)) =
      if s = 0 then (if a.depth ≤ b.depth then 1 else 2) else after s (mask t) + 2 := by
  cases s <;> by_cases test : a.depth ≤ b.depth <;>
    simp [after,mask,test,Slots.select]

/-- A stronger bound when no sample passed is used across a pair boundary. -/
theorem after_bounds (h : Mono xs) (α : ℝ) :
    let k := hits α xs
    let s := hits α (chosen xs)
    let p := after s (mask xs)
    p ≤ k ∧ k ≤ p + 2 ∧ (s = 0 → k ≤ 1) := by
  induction xs using chosen.induct with
  | case1 => simp [chosen,hits,after]
  | case2 a =>
    cases test : passed α a <;> simp [chosen,hits,after,test]
  | case3 a b t ih =>
    have hb : Mono (b::t) := (List.pairwise_cons.mp h).2
    have ht : Mono t := (List.pairwise_cons.mp hb).2
    specialize ih ht
    dsimp only at ih ⊢
    rw [chosen,hits_cons,hits_cons,hits_cons]
    cases good : passed α b with
    | true =>
      have g := (List.pairwise_cons.mp h).1 b (by simp) α good
      have sel : passed α (if a.depth ≤ b.depth then a else b) = true := by
        split <;> assumption
      rw [g,sel]
      simp [after_pair]
      split_ifs <;> omega
    | false =>
      have z : hits α t = 0 := by simp [hits,none_left hb good]
      have m : hits α (chosen t) = 0 := by
        by_contra hn
        obtain ⟨le,_,_⟩ := ih
        cases e : hits α (chosen t) with
        | zero => contradiction
        | succ s => rw [e,after] at le; omega
      rw [z,m]
      by_cases shallow : a.depth ≤ b.depth
      · cases g : passed α a <;> simp [shallow,g,after,mask,Slots.select]
      · cases g : passed α a <;> simp [shallow,good,after]

/-- Only the two positions immediately after p's predecessor are probed. -/
def step (α : ℝ) (xs : List Key) (p : ℕ) :=
  if probe α xs p then if probe α xs (p+1) then p+2 else p+1 else p

def descend (α : ℝ) (xs : List Key) (s : ℕ) :=
  step α xs (after s (mask xs))

theorem descend_correct (h : Mono xs) (α : ℝ) :
    descend α xs (hits α (chosen xs)) = hits α xs := by
  have z := after_bounds h α
  dsimp only at z
  unfold descend step
  simp only [probe_iff h]
  split_ifs <;> omega

end FormalResearch.Discrete.Offset.Search
