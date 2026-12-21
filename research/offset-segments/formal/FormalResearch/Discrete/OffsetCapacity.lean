import FormalResearch.Discrete.OffsetWordLayout

/-!
# Word capacity of the full retained image

Count aligned arrays and headers independently for every stream, even
empty streams. There are 15 tapes per node, plus two per directory
entry. The two cells of the auxiliary-array handle are also charged.
-/
noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Words

variable {b : ℕ}

def Pair.cost (p : Pair b) := p.counts.cost + p.high.cost

def Fields.cost (f : Fields b) := f.data.cost + f.marks.cost

def Masks.cost (m : Masks b) :=
  m.pre.cost + m.suf.cost + m.opt.cost + m.left.cost + m.right.cost

def Node.cost (c : Node b) :=
  c.pre.cost + c.suf.cost + c.opt.cost + c.routes.cost +
  c.lengths.cost + c.starts.cost + c.fields.cost +
  2 + (c.aux.toList.map Pair.cost).sum + c.source.cost + c.marks.cost

def capacity (t : Image b) := (t.toList.map Node.cost).sum

theorem rows_cost (b : ℕ) (u : Directory.Table) :
    block b * ((rows b u).map Pair.cost).sum ≤
      9*u.bits + 32*(block b*u.size) := by
  induction u with
  | empty => simp [rows,Directory.Table.bits,Directory.Table.size]
  | node e l r x y =>
    have c := tape_cost b e.counts
    have d := tape_cost b e.high
    simp only [rows,List.map_cons,List.map_append,List.sum_cons,List.sum_append,
      Pair.cost,pair,Directory.Table.bits,Directory.Entry.bits,Directory.Table.size,
      Nat.mul_add,Nat.mul_one]
    omega

theorem fields_cost (b : ℕ) (u : Stream.Code) :
    block b * (fields b u).cost ≤ 9*u.bits + 32*block b := by
  have x := tape_cost b u.data
  have y := tape_cost b u.marks
  simp only [Fields.cost,fields,Stream.Code.bits,Nat.mul_add]
  omega

theorem masks_cost (b : ℕ) (u : Wire.Masks) :
    block b * (masks b u).cost ≤ 9*u.bits + 80*block b := by
  have x := tape_cost b u.pre
  have y := tape_cost b u.suf
  have z := tape_cost b u.opt
  have l := tape_cost b u.left
  have r := tape_cost b u.right
  simp only [Masks.cost,masks,Wire.Masks.bits,Nat.mul_add]
  omega

theorem node_cost (b : ℕ) (c : Wire.Node) :
    block b * (node b c).cost ≤
      9*c.bits + 242*block b + 32*(block b*c.aux.size) := by
  have x := tape_cost b c.pre
  have y := tape_cost b c.suf
  have z := tape_cost b c.opt
  have p := fields_cost b c.routes
  have l := tape_cost b c.central.lengths
  have s := tape_cost b c.central.starts
  have f := fields_cost b c.fields
  have d := rows_cost b c.aux
  have u := masks_cost b c.source
  have m := tape_cost b c.marks
  simp only [Node.cost,node,List.toList_toArray,Wire.Node.bits,Nat.mul_add]
  omega

theorem flattened_cost (b : ℕ) (t : Wire.Image) :
    block b * ((flatten b t).map Node.cost).sum ≤
      9*t.bits + 242*(block b*t.nodes) + 32*(block b*t.directories) := by
  induction t with
  | leaf c =>
    simpa [flatten,Wire.Image.bits,Wire.Image.nodes,Wire.Image.directories]
      using node_cost b c
  | fork c l r x y =>
    have z := node_cost b c
    simp only [flatten,List.map_cons,List.map_append,List.sum_cons,List.sum_append,
      Wire.Image.bits,Wire.Image.nodes,Wire.Image.directories,Nat.mul_add,Nat.mul_one]
    omega

theorem capacity_bound (P : ℕ → ℝ) (a h : ℕ) (wide : h+1 ≤ block b) :
    capacity (flatten b (Wire.encode P a h)).toArray ≤ 1877*2^h := by
  let t := Wire.encode P a h
  obtain ⟨bits,dirs,nodes⟩ := Wire.bit_budget P a h
  have x := Nat.mul_le_mul_right (2^h) wide
  have y := Nat.mul_le_mul_left (block b) dirs
  have z := Nat.mul_le_mul_left (block b) (show t.nodes ≤ 2*2^h by unfold t; omega)
  rw [← Nat.mul_assoc,Nat.mul_comm (block b) 5,Nat.mul_assoc] at y
  rw [← Nat.mul_assoc,Nat.mul_comm (block b) 2,Nat.mul_assoc] at z
  apply Nat.le_of_mul_le_mul_left _ (show 0 < block b by omega)
  have f := flattened_cost b t
  simp only [capacity]
  rw [← Nat.mul_assoc,Nat.mul_comm (block b) 1877,Nat.mul_assoc]
  unfold t at z f
  omega

end FormalResearch.Discrete.Offset.Search.Words
