import FormalResearch.Discrete.OffsetArena
import FormalResearch.Discrete.OffsetTraversal

/-!
# End-to-end charged range index

No certificate, supply of candidates, prefix oracle, layout or query
advice is required from the caller. The return value contains a prefix
array and packed arrays, never a Wire.Image or an augmented key. Work,
peak and query ticks are ghost outputs of the schedules.

See RAM.md for the RAM interpretation of phase units, exact-real cells,
one-owner array updates, and rank/select primitives. These are bounds
on mathematical resource counters, not Lean evaluation or C++.
-/
noncomputable section
namespace FormalResearch.Discrete.Offset.Search.RAM

open Words

def scale (h : ℕ) := param (4*h)

theorem scale_ok (h : ℕ) :
    0 < scale h ∧ h+1 ≤ block (scale h) ∧ 4*h ≤ block (scale h) ∧
    block (scale h) ≤ 16*(h+1) ∧ field (scale h)*(scale h+1) ≤ 128*(h+1) := by
  obtain ⟨pos,lo,hi⟩ := widths (4*h)
  have size := packet_width pos
  unfold scale
  omega

structure Index where
  sums : Array ℝ
  h : ℕ
  data : Image (scale h)

def Index.prefixAt (t : Index) (i : ℕ) := t.sums.getD (min i (t.sums.size-1)) 0

def Index.query (t : Index) (l r : ℕ) (α : ℝ) :=
  answer t.prefixAt t.data t.h l r α

/-- Count a shared table allowance of N, all vector headers and payloads,
the prefix array, and constant outer header. -/
def Index.retained (t : Index) := 8 + 2^t.h + t.sums.size + capacity t.data

structure Result where
  index : Index
  work : ℕ
  peak : ℕ

/-- Three prefix passes, sizing, a shared table allowance, and blank
preorder slots are charged before the actual fill. For space we may
even keep the input, prefix scratch and table construction scratch for
the entire fill and reserve all empty slots twice. -/
def construct (x : ℕ → ℝ) (n : ℕ) : Result :=
  let sums := (prefixes x n).reverse.toArray
  let h := Wire.height n
  let q := build (scale h) (fun i => sums.getD (min i n) 0) h
  let t : Index := ⟨sums,h,q.data⟩
  let setup := 3*(n+1) + h + 8 + 2^h + slots h
  ⟨t,setup + q.work,t.retained + n + setup + q.peak⟩

theorem construct_eq (x : ℕ → ℝ) (n : ℕ) :
    let t := (construct x n).index
    let h := Wire.height n
    t.sums.size = n+1 ∧ t.prefixAt = table x n ∧
    t.data = (flatten (scale h) (Wire.encode (table x n) 0 h)).toArray := by
  have size : (construct x n).index.sums.size = n+1 := Wire.prefix_size x n
  refine ⟨size,?_,(build_ok _ _ _).1⟩
  funext i
  rw [Index.prefixAt,size,Nat.add_sub_cancel]
  rfl

theorem prepare_cost (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    let v := construct x n
    v.work ≤ 5632*(n*(n.log2+1)) ∧ v.index.retained ≤ 3776*n ∧ v.peak ≤ 6624*n := by
  let h := Wire.height n
  let P := table x n
  let q := build (scale h) P h
  let setup := 3*(n+1) + h + 8 + 2^h + slots h
  let t := (construct x n).index
  obtain ⟨lo,hi,height⟩ := Wire.encloses n hn
  change 2^h < 2*n at hi
  change h ≤ n.log2+1 at height
  have bound : setup ≤ 24*n := by
    have := Nat.log2_le_self n
    unfold setup slots
    omega
  obtain ⟨eq,work,space⟩ := build_ok (scale h) P h
  have cap := capacity_bound P 0 h (scale_ok h).2.1
  have size : t.sums.size = n+1 := (construct_eq x n).1
  have stored : t.retained ≤ 3776*n := by
    change 8 + 2^h + t.sums.size + capacity q.data ≤ _
    unfold q
    rw [eq]
    omega
  have limit : (h+1)*2^h ≤ 4*(n*(n.log2+1)) := by
    have a := Nat.mul_le_mul (show h+1 ≤ 2*(n.log2+1) by omega) hi.le
    rw [Nat.mul_mul_mul_comm,Nat.mul_comm (n.log2+1) n] at a
    exact a
  have lower : n ≤ n*(n.log2+1) := by rw [Nat.mul_succ]; omega
  change setup + q.work ≤ _ ∧ t.retained ≤ _ ∧ t.retained + n + setup + q.peak ≤ _
  unfold q
  exact ⟨by omega,stored,by omega⟩

theorem query_cost (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (l r : ℕ) (α : ℝ)
    (valid : l < r) (inside : r ≤ n) :
    let t := (construct x n).index
    let q := t.query l r α
    Wire.Correct x α l r q.1 ∧ q.2 ≤ 1431*(n.log2+1) := by
  let h := Wire.height n
  obtain ⟨lo,_,height⟩ := Wire.encloses n hn
  obtain ⟨_,prefixEq,dataEq⟩ := construct_eq x n
  obtain ⟨pos,_,wide,_,_⟩ := scale_ok h
  have root := at_root (scale h) (table x n) 0 h
  obtain ⟨eq,paid⟩ := answer_ok pos wide root l r α
  obtain ⟨fuel,visits,ok⟩ := Wire.answer_ok x α lo valid inside
  dsimp only [Index.query]
  rw [prefixEq,dataEq]
  refine ⟨eq.symm ▸ ok,paid.trans ?_⟩
  have rates : Charge.control = 1 ∧ Charge.bisect = 49 ∧
      Charge.visit = 246 ∧ Charge.score = 3 := by decide
  rw [rates.1,rates.2.1,rates.2.2.1,rates.2.2.2]
  unfold h
  omega

/-- The full arbitrary-range theorem. All constants are in the charged
model. Bounds hold pointwise, including n=1, padded non-powers of two,
arbitrary real offsets and arbitrary ties. -/
theorem range_index (x : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    let v := construct x n
    v.work ≤ 5632*(n*(n.log2+1)) ∧
    v.index.retained ≤ 3776*n ∧ v.peak ≤ 6624*n ∧
    ∀ (l r : ℕ) (α : ℝ), l < r → r ≤ n →
      let q := v.index.query l r α
      Wire.Correct x α l r q.1 ∧ q.2 ≤ 1431*(n.log2+1) := by
  obtain ⟨work,space,peak⟩ := prepare_cost x hn
  exact ⟨work,space,peak,query_cost x hn⟩

end FormalResearch.Discrete.Offset.Search.RAM
