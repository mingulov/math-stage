import FormalResearch.Discrete.OffsetWordBits

/-!
# A fixed-size packet of small offsets

Let w = b². A packet holds b+1 fields of 4b bits apiece in a single
bitvector of at most 8w bits. Each offset in [0,w²] fits, including
the extra boundary at the end. Division into groups never depends
on a query price or on exact-real bit operations.
-/

namespace FormalResearch.Discrete.Offset.Search.Words

def field (b : ℕ) := 4*b
def block (b : ℕ) := b*b
abbrev Packet (b : ℕ) := BitVec (field b * (b+1))

theorem packet_width {b : ℕ} (hb : 0 < b) :
    field b * (b+1) ≤ 8*block b := by
  have t := Nat.mul_le_mul_right b hb
  simp only [Nat.one_mul] at t
  simp only [field,block,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  omega

theorem offset_fits (b : ℕ) : block b * block b < 2 ^ field b := by
  have lt := Nat.pow_lt_pow_left (Nat.lt_two_pow_self (n:=b)) (show (4:ℕ) ≠ 0 by decide)
  rw [←pow_mul,Nat.mul_comm b 4] at lt
  simpa only [block,field,show b^4 = b*b*(b*b) by
    rw [show 4=2+2 by decide,pow_add,pow_two]] using lt

def packet (b : ℕ) (f : ℕ → ℕ) : Packet b :=
  mkWord _ fun j => (Stream.digits (field b) (f (j / field b)))[j % field b]?.getD false

def readPacket {b : ℕ} (a : Packet b) (i : ℕ) : ℕ :=
  Stream.value (List.ofFn (n := field b) (fun j => a.getLsbD (field b * i + j.val)))

theorem read_packet {b i : ℕ} (hb : 0 < b) (f : ℕ → ℕ) (hi : i ≤ b)
    (bound : f i ≤ block b * block b) :
    readPacket (packet b f) i = f i := by
  have fit := lt_of_le_of_lt bound (offset_fits b)
  rw [readPacket]
  suffices (List.ofFn (n := field b) (fun j =>
      (packet b f).getLsbD (field b*i+j.val))) = Stream.digits (field b) (f i) by
    rw [this,Stream.inverse _ _ fit]
  apply List.ext_getElem (by simp [Stream.digit_count])
  intro j hj hk
  have v : j < field b := by simpa [Stream.digit_count] using hk
  have ht := Nat.mul_le_mul_left (field b) hi
  have idx : field b*i+j < field b*(b+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have pos : 0 < field b := by unfold field; omega
  simp only [List.getElem_ofFn,packet]
  rw [get_mkWord _ idx,Nat.add_comm (field b*i),
    Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt v,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v,List.getElem?_eq_getElem hk,Option.getD_some]

end FormalResearch.Discrete.Offset.Search.Words
