import FormalResearch.Discrete.OffsetContract

/-!
# An aggregate cover certificate for a capped explicit alternative

No claim that an array of small total size alone makes separate
binary searches cheap. The gate uses upper bounds for every prefix,
suffix and arbitrary interval of each block. This is a mathematical
proof of the certificate and the dispatcher budget, not certification
of native execution or its allocation behavior.
-/
namespace FormalResearch.Discrete.Offset.Search.Hybrid

structure Budget where
  full : ℕ
  pre : ℕ
  suf : ℕ
  any : ℕ

inductive Costs : ℕ → Type
  | leaf (full : ℕ) : Costs 0
  | fork {h : ℕ} (full : ℕ) (left right : Costs h) : Costs (h+1)

def leaf (w : ℕ) : Budget := ⟨w,w,w,w⟩

def join (w : ℕ) (l r : Budget) : Budget :=
  ⟨w,max w (max l.pre (l.full+r.pre)),
   max w (max r.suf (l.suf+r.full)),
   max w (max l.any (max r.any (l.suf+r.pre)))⟩

def budget : {h : ℕ} → Costs h → Budget
  | _, .leaf w => leaf w
  | _, .fork w l r => join w (budget l) (budget r)

def span (B h : ℕ) := B*2^h

theorem span_zero (B : ℕ) : span B 0 = B := by simp [span]

theorem span_succ (B h : ℕ) : span B (h+1) = span B h + span B h := by
  simp only [span,pow_succ,Nat.mul_two,Nat.mul_add]

/-- Count only independent local bisections. A partial terminal block
has none: its scan is charged separately. -/
def probes (B : ℕ) : {h : ℕ} → Costs h → ℕ → ℕ → ℕ → ℕ
  | _, .leaf w, a, l, r => if l = a ∧ r = a+B then w else 0
  | h+1,.fork w u v,a,l,r =>
    if l=a ∧ r=a+span B (h+1) then w else
    let m := a+span B h
    if r ≤ m then probes B u a l r else
    if m ≤ l then probes B v m l r else
      probes B u a l m + probes B v m m r

theorem certificate {B : ℕ} {h : ℕ} (t : Costs h) (a l r : ℕ)
    (lo : a ≤ l) (hi : r ≤ a+span B h) (proper : l < r) :
    let q := probes B t a l r
    let c := budget t
    q ≤ c.any ∧ (l=a → q ≤ c.pre) ∧ (r=a+span B h → q ≤ c.suf) := by
  induction t generalizing a l r with
  | leaf w => simp only [probes,budget,leaf]; split <;> simp
  | @fork h w u v left right =>
    let m := a+span B h
    rw [span_succ] at hi
    simp only [budget,join,probes]
    split_ifs with whole inLeft inRight
    · exact ⟨by omega,fun _ => by omega,fun _ => by omega⟩
    · obtain ⟨al,pl,_⟩ := left a l r lo (show r ≤ a+span B h from inLeft) proper
      refine ⟨by omega,fun same => by have := pl same; omega,?_⟩
      intro endEq
      rw [span_succ] at whole endEq
      have zero : span B h = 0 := by omega
      exact False.elim (by omega)
    · obtain ⟨ar,_,sr⟩ := right m l r (show m ≤ l from inRight)
        (show r ≤ m+span B h by dsimp [m]; omega) proper
      dsimp only [m] at ar sr
      refine ⟨by omega,?_,?_⟩
      · intro same
        have zero : span B h = 0 := by omega
        have contradiction : r ≤ a+span B h := by omega
        exact False.elim (inLeft contradiction)
      · intro endEq
        rw [span_succ] at endEq
        have e : r = m+span B h := by dsimp [m]; omega
        have := sr e
        omega
    · have aL : l < m := by omega
      have rR : m < r := by omega
      have bound : r ≤ m+span B h := by dsimp [m]; omega
      obtain ⟨_,pu,su⟩ := left a l m lo le_rfl aL
      obtain ⟨_,pv,sv⟩ := right m m r le_rfl bound rR
      have s := su rfl
      have p := pv rfl
      dsimp only [m] at s p
      refine ⟨by omega,?_,?_⟩
      · intro eql
        -- A left piece starting at the block base is a full child.
        have e : probes B u a l m = (budget u).full := by
          subst l
          cases u <;> simp [probes,budget,leaf,join,m,span_zero]
        dsimp only [m] at e
        omega
      · intro eqr
        rw [span_succ] at eqr
        have same : r = m+span B h := by dsimp [m]; omega
        have e : probes B v m m r = (budget v).full := by
          rw [same]
          cases v <;> simp [probes,budget,leaf,join,span_zero]
        dsimp only [m] at e
        omega

/-- Bisection of a list of k candidates uses at most the least t with
k ≤ 2^t comparisons: the two possible remaining widths fit in 2^(t−1).
Use one comparison only while the width is greater than one. -/
theorem bisect_width {q w : ℕ} (size : w ≤ 2^(q+1)) :
    w/2 ≤ 2^q ∧ w-w/2 ≤ 2^q := by
  rw [pow_succ] at size
  have z := Nat.div_add_mod w 2
  have rem := Nat.mod_lt w (by decide : 0 < 2)
  omega

def comparisons (choose : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | q+1,w => if 1 < w then
      1+comparisons choose q (if choose q w then w-w/2 else w/2)
    else 0

def remaining (choose : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
  | 0,w => w
  | q+1,w => if 1 < w then
      remaining choose q (if choose q w then w-w/2 else w/2)
    else w

theorem binary_paid (choose : ℕ → ℕ → Bool) {q w : ℕ} (size : w ≤ 2^q) :
    comparisons choose q w ≤ q ∧ remaining choose q w ≤ 1 := by
  induction q generalizing w with
  | zero => exact ⟨le_rfl,by simpa [remaining] using size⟩
  | succ q ih =>
    obtain ⟨a,b⟩ := bisect_width size
    simp only [comparisons,remaining]
    split_ifs
    · obtain ⟨f,g⟩ := ih b
      exact ⟨by omega,g⟩
    · obtain ⟨f,g⟩ := ih a
      exact ⟨by omega,g⟩
    · exact ⟨Nat.zero_le _,by omega⟩

/-- For stride s, sample ordinal j stores key (j+1)s−1.
If precisely x keys are through the price, the passing sample prefix
is exactly floor(x/s), including when x ends a repeated price run. -/
theorem sample_passes {s x j : ℕ} (pos : 0 < s) :
    (j+1)*s-1 < x ↔ j < x/s := by
  have mul : 0 < (j+1)*s := Nat.mul_pos (by omega) pos
  rw [show (j+1)*s-1 < x ↔ (j+1)*s ≤ x by omega, ← Nat.le_div_iff_mul_le pos]
  omega

theorem sample_window {s n x : ℕ} (pos : 0 < s) (inside : x ≤ n) :
    let lo := x/s*s
    let hi := min n (lo+s)
    lo ≤ x ∧ x ≤ hi ∧ hi-lo ≤ s := by
  have z := Nat.div_add_mod x s
  rw [Nat.mul_comm s (x/s)] at z
  have r := Nat.mod_lt x pos
  dsimp only
  exact ⟨by omega,le_min inside (by omega),by omega⟩

/-- The gate certifies a bound for one genuine arbitrary-range query,
not a bound per covered node. Here h is the retained height, after
trimming the leaves to blocks of width B; H ≥ h is the input height. -/
theorem guarded_query {B h H : ℕ} (t : Costs h) (a l r k : ℕ)
    (lo : a ≤ l) (hi : r ≤ a+span B h) (proper : l < r)
    (ok : (budget t).any ≤ k*(H+1)) :
    probes B t a l r ≤ k*(H+1) :=
  ((certificate t a l r lo hi proper).1).trans ok

/-- A possibly abandoned traversal. 'skip' occurs at any height.
The pilot and the final compaction are accounted for separately. -/
inductive Attempt : ℕ → Type
  | skip {h : ℕ} : Attempt h
  | leaf : Attempt 0
  | fork {h : ℕ} (left right : Attempt h) : Attempt (h+1)

/-- Sum of actual visited block widths; each local pass costs at most
a constant times this quantity. -/
def mass (B : ℕ) : {h : ℕ} → Attempt h → ℕ
  | _, .skip => 0
  | _, .leaf => B
  | h+1,.fork l r => span B (h+1)+mass B l+mass B r

theorem attempt_mass (B : ℕ) {h : ℕ} (t : Attempt h) :
    mass B t ≤ (h+1)*span B h := by
  induction t with
  | skip => exact Nat.zero_le _
  | leaf => simp [mass,span_zero]
  | @fork h l r a b =>
    simp only [mass,span_succ,Nat.add_mul,Nat.one_mul,Nat.mul_add] at *
    omega

/-- Only one local solver's work area is live. A frame remains while
visiting a child, but the parent's transient local catalog does not. -/
def transient (B rate : ℕ) : {h : ℕ} → Attempt h → ℕ
  | _, .skip => 0
  | _, .leaf => 1+rate*B
  | h+1,.fork l r =>
    1+max (rate*span B (h+1)) (max (transient B rate l) (transient B rate r))

theorem attempt_transient (B rate : ℕ) {h : ℕ} (t : Attempt h) :
    transient B rate t ≤ (h+1)+rate*span B h := by
  induction t with
  | skip => exact Nat.zero_le _
  | leaf => rw [transient,span_zero]
  | @fork h l r a b =>
    simp only [transient,span_succ,Nat.mul_add]
    omega

/-- Sequential adaptive attempt then packed construction. The output
arena allowance includes both explicit copies during compaction.
The larger phase peak is the maximum, not the sum, because the
aborted candidate is destroyed before allocating the fallback. -/
theorem attempt_then_fallback (B rate n capWords explicitHeader packedWork packedPeak : ℕ)
    {h : ℕ} (t : Attempt h) (encloses : span B h < 2*n)
    (floorHeight : h ≤ n.log2+1)
    (build : packedWork ≤ 5632*(n*(n.log2+1)))
    (space : packedPeak ≤ 6624*n) :
    rate*mass B t + packedWork ≤ (4*rate+5632)*(n*(n.log2+1)) ∧
    max (2*capWords*n+explicitHeader+transient B rate t) packedPeak ≤
      explicitHeader+(2*capWords+2*rate+6627)*n := by
  have cap : (h+1)*span B h ≤ 4*(n*(n.log2+1)) := by
    have z := Nat.mul_le_mul (show h+1 ≤ 2*(n.log2+1) by omega) encloses.le
    rw [Nat.mul_mul_mul_comm,Nat.mul_comm (n.log2+1) n] at z
    exact z
  have w := Nat.mul_le_mul_left rate ((attempt_mass B t).trans cap)
  have x := Nat.mul_le_mul_left rate encloses.le
  have bound := attempt_transient B rate t
  have log := Nat.log2_le_self n
  have pos : 0 < n := by omega
  constructor
  · rw [← Nat.mul_assoc,Nat.mul_comm rate 4,Nat.mul_assoc] at w
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  · rw [← Nat.mul_assoc,Nat.mul_comm rate 2,Nat.mul_assoc] at x
    simp only [Nat.add_mul,Nat.mul_assoc]
    apply max_le
    · omega
    · omega

/-- The pilot inspects at most two blocks of width N/64. A root
sample keeps at most one key per 64 original augmented positions. -/
theorem addons_counts (N rows : ℕ) (fits : rows ≤ 6*N) :
    2*(N/64) ≤ N/32 ∧ rows/64 ≤ (6*N)/64 :=
  ⟨by omega,Nat.div_le_div_right fits⟩

/-- Add separate linear passes/cells for prefix and array setup, the
pilot, explicit compaction, and the optional packed root sample.
The rates state the cost model for those phases, not CPU timings. -/
theorem account_addons {n build workspace overheadWork overheadSpace coreT coreS extraT extraS : ℕ}
    (t : build ≤ coreT*(n*(n.log2+1))) (s : workspace ≤ coreS*n)
    (u : overheadWork ≤ extraT*n) (v : overheadSpace ≤ extraS*n) :
    build+overheadWork ≤ (coreT+extraT)*(n*(n.log2+1)) ∧
    workspace+overheadSpace ≤ (coreS+extraS)*n := by
  have nL : n ≤ n*(n.log2+1) := by rw [Nat.mul_succ]; omega
  rw [Nat.add_mul,Nat.add_mul]
  exact ⟨Nat.add_le_add t (u.trans (Nat.mul_le_mul_left extraT nL)),Nat.add_le_add s v⟩

end FormalResearch.Discrete.Offset.Search.Hybrid
