import FormalResearch.Discrete.OffsetWordAddress

/-!
# Flatten the range tree; index all streams and origin tables

The retained image is an array rather than an inductive hierarchy. The
relation At is a proof invariant for a subtree, not a stored function.
-/
noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Words

variable {b : ℕ}

structure Masks (b : ℕ) where
  pre : Tape b
  suf : Tape b
  opt : Tape b
  left : Tape b
  right : Tape b

def masks (b : ℕ) (u : Wire.Masks) : Masks b :=
  ⟨pack b u.pre,pack b u.suf,pack b u.opt,pack b u.left,pack b u.right⟩

structure Node (b : ℕ) where
  pre : Tape b
  suf : Tape b
  opt : Tape b
  routes : Fields b
  lengths : Tape b
  starts : Tape b
  fields : Fields b
  aux : Array (Pair b)
  source : Masks b
  marks : Tape b

def node (b : ℕ) (c : Wire.Node) : Node b :=
  ⟨pack b c.pre,pack b c.suf,pack b c.opt,fields b c.routes,pack b c.central.lengths,
   pack b c.central.starts,fields b c.fields,(rows b c.aux).toArray,masks b c.source,
   pack b c.marks⟩

def blank (b : ℕ) : Node b :=
  let t := pack b []
  ⟨t,t,t,⟨t,t⟩,t,t,⟨t,t⟩,#[],⟨t,t,t,t,t⟩,t⟩

abbrev Image (b : ℕ) := Array (Node b)

def flatten (b : ℕ) : Wire.Image → List (Node b)
  | .leaf c => [node b c]
  | .fork c l r => node b c :: (flatten b l ++ flatten b r)

theorem flatten_size (b : ℕ) (t : Wire.Image) :
    (flatten b t).length = t.nodes := by
  induction t with
  | leaf => rfl
  | fork c l r ih jh => simp only [flatten,List.length_cons,List.length_append,
      Wire.Image.nodes,ih,jh]; omega

theorem node_at (b : ℕ) (P : ℕ → ℝ) (a h : ℕ) (p : Path) :
    (flatten b (Wire.encode P a h))[skip h p]? =
      some (node b (Wire.sub (Wire.encode P a h) p).root) := by
  induction h generalizing a p with
  | zero => cases p <;> rfl
  | succ h ih =>
    cases p with
    | nil => rfl
    | cons x q =>
      have left := (Wire.bit_budget P a h).2.2
      rw [← flatten_size b,← pow_succ'] at left
      have valid := List.getElem?_eq_some_iff.mp (ih a q)
      cases x
      · rw [Wire.encode,flatten,skip]
        simp only [Bool.false_eq_true,↓reduceIte,Nat.one_add,List.getElem?_cons_succ,
          List.getElem?_append_left valid.choose]
        exact ih _ _
      · rw [Wire.encode,flatten,skip,if_pos rfl,←left,show
          (flatten b (Wire.encode P a h)).length + 1 + skip h q =
          ((flatten b (Wire.encode P a h)).length + skip h q)+1 by omega,
          List.getElem?_cons_succ,List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left]
        exact ih _ _

def load (t : Image b) (j : ℕ) := fetch t j (blank b)

def At (t : Image b) (j h : ℕ) (u : Wire.Image) :=
  ∀ p : Path, load t (j + skip h p) = node b (Wire.sub u p).root

theorem at_root (b : ℕ) (P : ℕ → ℝ) (a h : ℕ) :
    At (flatten b (Wire.encode P a h)).toArray 0 h (Wire.encode P a h) := by
  intro p
  simp only [load,fetch,Nat.zero_add,List.getElem?_toArray,node_at,Option.getD_some]

theorem At.here {t : Image b} {j h : ℕ} {u : Wire.Image} (ok : At t j h u) :
    load t j = node b u.root := by
  have eq : skip h [] = 0 := by cases h <;> rfl
  simpa only [eq,Nat.add_zero,Wire.sub] using ok []

theorem At.down {t : Image b} {j h : ℕ} {u : Wire.Image} (ok : At t j h u) (p : Path) :
    At t (j + skip h p) (h - p.length) (Wire.sub u p) := by
  intro q
  rw [← sub_append,← ok,skip_append,Nat.add_assoc]

theorem At.below {t : Image b} {j h : ℕ} {u : Wire.Image} (ok : At t j h u)
    (a : ℕ) (p : Path) :
    At t (j + skip h p) (Local.address a h p).2 (Wire.sub u p) := by
  rw [address_height]
  exact ok.down p

end FormalResearch.Discrete.Offset.Search.Words
