import FormalResearch.Discrete.OffsetAnswer

/-!
# One finite range index, with canonical outputs and logical storage bounds

The only real-valued storage is the prefix array of size n+1. Each other
payload is a Boolean list. We count their total length separately from
the numbers of directory entries and tree nodes. Neither the time taken
by these specifications nor the layout of Lean values is a RAM bound.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Wire

def Masks.bits (m : Masks) :=
  m.pre.length + m.suf.length + m.opt.length + m.left.length + m.right.length

def Node.bits (c : Node) :=
  (c.pre.length + c.suf.length + c.opt.length + c.routes.bits +
    c.central.lengths.length + c.central.starts.length) +
    c.fields.bits + c.aux.bits + c.source.bits + c.marks.length

def Image.bits : Image → ℕ
  | .leaf c => c.bits
  | .fork c L R => c.bits + L.bits + R.bits

def Image.directories : Image → ℕ
  | .leaf c => c.aux.size
  | .fork c L R => c.aux.size + L.directories + R.directories

def Image.nodes : Image → ℕ
  | .leaf _ => 1
  | .fork _ L R => 1 + L.nodes + R.nodes

theorem mask_bits (xs : List Source) : (masks xs).bits = 5*xs.length := by
  simp only [Masks.bits,masks,List.length_map]
  omega

theorem node_bits (h : ℕ) (c : Packed.Node) : (store h c).bits = Storage.nodeBits h c := by
  simp only [Node.bits,store,mask_bits,Storage.nodeBits,Storage.fieldBits,Storage.localBits]

theorem size_eq (P : ℕ → ℝ) (b h : ℕ) :
    (encode P b h).bits = Storage.payload h (Packed.encode P b h) ∧
    (encode P b h).directories = Storage.directories (Packed.encode P b h) ∧
    (encode P b h).nodes = Storage.nodes (Packed.encode P b h) := by
  induction h generalizing b with
  | zero => exact ⟨node_bits _ _,rfl,rfl⟩
  | succ h ih =>
    obtain ⟨a,c,d⟩ := ih b
    obtain ⟨e,f,g⟩ := ih (b+2^h)
    simp only [encode,Packed.encode,Image.bits,Image.directories,Image.nodes,
      Storage.payload,Storage.directories,Storage.nodes,Nat.add_sub_cancel,node_bits,
      a,c,d,e,f,g]
    exact ⟨trivial,rfl,trivial⟩

theorem bit_budget (P : ℕ → ℝ) (b h : ℕ) :
    let t := encode P b h
    t.bits ≤ 137*((h+1)*2^h) ∧ t.directories ≤ 5*2^h ∧ t.nodes + 1 = 2*2^h := by
  obtain ⟨a,c,d⟩ := size_eq P b h
  dsimp only
  rw [a,c,d]
  exact Storage.logical_size P h b

def height (n : ℕ) := if n ≤ 1 then 0 else (n-1).log2+1

theorem encloses (n : ℕ) (nonempty : 0 < n) :
    n ≤ 2^height n ∧ 2^height n < 2*n ∧ height n ≤ n.log2 + 1 := by
  rw [height]
  split
  · simp only [pow_zero]; omega
  · have upper := Nat.log2_self_le (show n-1 ≠ 0 by omega)
    have lower := Nat.lt_log2_self (n:=n-1)
    have bound := (Nat.le_log2 (show n ≠ 0 by omega)).mpr
      (upper.trans (Nat.sub_le _ _))
    rw [pow_succ] at lower ⊢
    omega

structure Index where
  sums : Array ℝ
  h : ℕ
  data : Image

def construct (x : ℕ → ℝ) (n : ℕ) : Index :=
  ⟨(prefixes x n).reverse.toArray,height n,encode (table x n) 0 (height n)⟩

def Index.prefixAt (t : Index) (i : ℕ) := t.sums.getD (min i (t.sums.size-1)) 0

def Index.query (t : Index) (l r : ℕ) (α : ℝ) :=
  answer t.prefixAt t.h t.data l r α

theorem prefix_size (x : ℕ → ℝ) (n : ℕ) : (construct x n).sums.size = n+1 := by
  simp [construct,(prefixes_correct x n).1]

theorem prefix_eq (x : ℕ → ℝ) (n : ℕ) : (construct x n).prefixAt = table x n := by
  funext i
  rw [Index.prefixAt,prefix_size,Nat.add_sub_cancel]
  rfl

/-- Only a raw array and positive size. Query correctness refers to literal
input sums, all competitors, both tie breaks and the actual reported score.
The bounds are on logical objects, binary-search fuel and visits. -/
theorem range_index (x : ℕ → ℝ) (n : ℕ) (nonempty : 0 < n) :
    let t := construct x n
    let N := 2^t.h
    t.sums.size = n+1 ∧ n ≤ N ∧ N < 2*n ∧ t.h ≤ n.log2+1 ∧
    t.data.bits ≤ 137*((t.h+1)*N) ∧ t.data.directories ≤ 5*N ∧
    t.data.nodes+1 = 2*N ∧ t.data.root.source.pre.length.log2+1 ≤ t.h+3 ∧
    ∀ (l r : ℕ) (α : ℝ), l < r → r ≤ n →
      let a := t.query l r α
      a.visits ≤ 4*t.h+1 ∧ Correct x α l r a := by
  obtain ⟨lo,hi,size⟩ := encloses n nonempty
  obtain ⟨payload,dirs,cells⟩ := bit_budget (table x n) 0 (height n)
  have fuel := (answer_ok x 0 lo nonempty le_rfl).1
  refine ⟨prefix_size x n,lo,hi,size,payload,dirs,cells,fuel,?_⟩
  intro l r α valid inside
  dsimp only [Index.query]
  rw [prefix_eq]
  exact (answer_ok x α lo valid inside).2

end FormalResearch.Discrete.Offset.Search.Wire
