import FormalResearch.Discrete.OffsetPayload

/-!
# Total raw bit payload and directory headers over the balanced tree

The payload theorem and header count are independent of the contents of
the array. They are logical sizes only. The word layout, alignment,
constant-time rank/select and the construction workspace are paper bounds.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Storage

open Packed

def payload (h : ℕ) : Compressed → ℕ
  | .leaf c => nodeBits h c
  | .fork c L R => nodeBits h c + payload (h-1) L + payload (h-1) R

def directories : Compressed → ℕ
  | .leaf c => c.origins.aux.size
  | .fork c L R => c.origins.aux.size + directories L + directories R

def nodes : Compressed → ℕ
  | .leaf _ => 1
  | .fork _ L R => 1 + nodes L + nodes R

theorem payload_bound (P : ℕ → ℝ) (h b : ℕ) :
    payload h (encode P b h) ≤ 137*((h+1)*2^h) := by
  induction h generalizing b with
  | zero => exact node_bits P b 0
  | succ h ih =>
    have n := node_bits P b (h+1)
    have l := ih b
    have r := ih (b+2^h)
    simp only [encode,payload,Nat.add_sub_cancel]
    rw [pow_succ] at n
    rw [Nat.add_mul (h+1) 1,pow_succ,one_mul,← Nat.mul_assoc]
    omega

theorem node_count (P : ℕ → ℝ) (h b : ℕ) :
    nodes (encode P b h) + 1 = 2*2^h := by
  induction h generalizing b with
  | zero => rfl
  | succ h ih =>
    have l := ih b
    have r := ih (b+2^h)
    rw [encode,nodes,pow_succ]
    omega

private theorem at_root (P : ℕ → ℝ) (b h : ℕ) :
    (store P b h).origins.aux.size + 1 = 2*2^(h/2) := by
  dsimp only [store,Directory.encode]
  rw [Directory.table_size,pow_succ,Nat.mul_comm]

/-- A parity-independent potential: floor and ceiling together allow
the same constant to pay for the root of every complete subtree. -/
theorem directory_count (P : ℕ → ℝ) (h b : ℕ) :
    directories (encode P b h) + 2*2^(h/2) + 2*2^((h+1)/2) ≤ 5*2^h := by
  induction h generalizing b with
  | zero => rfl
  | succ h ih =>
    have l := ih b
    have r := ih (b+2^h)
    have n := at_root P b (h+1)
    have step : (h+1+1)/2 = h/2+1 := by omega
    rw [encode,directories,step,pow_succ 2 (h/2),pow_succ 2 h]
    omega

/-- Count only raw payload bits, origin-directory entries, and tree nodes,
in three different units. The last two are not one-bit objects. -/
theorem logical_size (P : ℕ → ℝ) (h b : ℕ) :
    let t := encode P b h
    payload h t ≤ 137*((h+1)*2^h) ∧ directories t ≤ 5*2^h ∧ nodes t + 1 = 2*2^h := by
  have lim := directory_count P h b
  exact ⟨payload_bound P h b, by omega, node_count P h b⟩

end FormalResearch.Discrete.Offset.Search.Storage
