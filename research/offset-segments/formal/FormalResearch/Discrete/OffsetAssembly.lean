import FormalResearch.Discrete.OffsetCapacity

/-!
# Interface to a linear-time rank/select builder

The pure functions raw, group, owner and pack specify array *contents*,
not an efficient evaluation order. A RAM builder provides those contents
with linear work and linear temporary cells per input, including a fixed
setup for empty vectors. Count the calls on the actual node, including
every directory entry. No call is shared between distinct tapes.
-/
namespace FormalResearch.Discrete.Offset.Search.Assembly
open Words

abbrev Streams := List (List Bool)

def aux : Directory.Table → Streams
  | .empty => []
  | .node e l r => e.counts :: e.high :: (aux l ++ aux r)

def streams (c : Wire.Node) : Streams :=
  [c.pre,c.suf,c.opt,c.routes.data,c.routes.marks,c.central.lengths,c.central.starts,
   c.fields.data,c.fields.marks,c.source.pre,c.source.suf,c.source.opt,c.source.left,
   c.source.right,c.marks] ++ aux c.aux

def bill (cost : List Bool → ℕ) (xs : Streams) := (xs.map cost).sum

def weight (xs : List Bool) := xs.length + 1

def units (c : Wire.Node) := bill weight (streams c)

theorem aux_units (u : Directory.Table) :
    bill weight (aux u) = u.bits + 2*u.size := by
  induction u with
  | empty => rfl
  | node e l r x y =>
    unfold bill at *
    simp only [aux,List.map_cons,List.map_append,List.sum_cons,List.sum_append,x,y,
      Directory.Table.bits,Directory.Entry.bits,Directory.Table.size]
    unfold weight
    omega

theorem units_eq (c : Wire.Node) :
    units c = c.bits + 15 + 2*c.aux.size := by
  have eq := aux_units c.aux
  unfold units
  unfold bill at *
  simp only [streams,List.map_append,List.sum_append,eq,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Wire.Node.bits,Wire.Masks.bits,Stream.Code.bits]
  unfold weight
  omega

theorem total_le {cost : List Bool → ℕ} {k : ℕ} (limit : ∀ x, cost x ≤ k * weight x)
    (xs : Streams) : bill cost xs ≤ k * bill weight xs := by
  induction xs with
  | nil => simp [bill]
  | cons x t ih =>
    unfold bill at *
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (limit x) ih

/-- k is uniform across input lengths, streams, and word parameters.
Work and temporary storage are distinct, in units of primitive operations
and bounded records respectively. Output cells are counted by capacity. -/
structure Builder (b k : ℕ) where
  write : List Bool → Tape b
  work : List Bool → ℕ
  scratch : List Bool → ℕ
  output : ∀ x, write x = pack b x
  time : ∀ x, work x ≤ k * weight x
  space : ∀ x, scratch x ≤ k * weight x

theorem covered {b k : ℕ} (p : Builder b k) (c : Wire.Node) :
    (streams c).map p.write = (streams c).map (pack b) ∧
    bill p.work (streams c) ≤ k * units c ∧
    bill p.scratch (streams c) ≤ k * units c := by
  rw [funext p.output]
  exact ⟨rfl,total_le p.time _,total_le p.space _⟩

end FormalResearch.Discrete.Offset.Search.Assembly
