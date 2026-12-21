import FormalResearch.Discrete.OffsetMerge

/-!
# A stored tree of augmented lists

The exponential depth bound is instantiated on the actual lists from raw
blocks. Each nonempty block contributes at most one local record per length
in each of the three source catalogs. A promoted item has its depth incremented.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search

variable {l r : ℕ}

private theorem anchored_length (l r : ℕ) (s : Bool) (k : ℕ) :
    (anchored l r s k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [anchored, ih]

private theorem anchored_size (P : ℕ → ℝ) (s : Bool) (hlr : l < r) :
    (anchoredIndex P l r s).changes.size + 1 ≤ r-l := by
  unfold anchoredIndex
  have n := anchored_length l r s (r-l)
  cases eq : anchored l r s (r-l) with
  | nil => rw [eq,List.length_nil] at n; omega
  | cons a t =>
    rw [eq,List.length_cons] at n
    simp only [Stair.pack,List.size_toArray,Stair.change_count,envelope]
    have := finish_height P (.base a) t
    rw [Stair.height] at this
    omega

def localSize (v : BlockIndex) :=
  v.pre.changes.size+1 + (v.suf.changes.size+1) + (v.opt.changes.size+1)

theorem local_bound (P : ℕ → ℝ) (hlr : l < r) :
    localSize (buildBlock P l r) ≤ 3*(r-l) := by
  let Q := fun i => P (i+l)
  have x := anchored_size P true hlr
  have y := anchored_size P false hlr
  have z := envelope_size Q (r-l) (by omega)
  simp only [localSize,buildBlock,Stair.pack,List.size_toArray,Stair.change_count]
  unfold Q at z
  omega

private theorem rep_add (a b : ℕ) :
    List.replicate a 0 ++ List.replicate b (0 : ℕ) = List.replicate (a+b) 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ,List.cons_append,ih,Nat.succ_add,List.replicate_succ]

private theorem zero_keys (s : Source) (v : Index) :
    (keys s v).map Key.depth = List.replicate (v.changes.size+1) 0 := by
  simp [keys,Function.comp_def,List.map_const', List.replicate_succ]

private theorem chosen_depths (xs : List Key) :
    (chosen xs).map Key.depth = Cascade.sample (xs.map Key.depth) := by
  induction xs using chosen.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b t ih =>
    simp only [chosen,List.map_cons,Cascade.sample,ih]
    split
    · next ge => rw [min_eq_left ge]
    · next lt => rw [min_eq_right (by omega)]

private theorem sample_depths (s : Source) (xs : List Key) :
    (sample s xs).map Key.depth = Cascade.promote (xs.map Key.depth) := by
  rw [sample,Cascade.promote,← chosen_depths,List.map_map,List.map_map]
  rfl

theorem augment_depths (v : BlockIndex) (xs ys : List Key) :
    ((augment v xs ys).map Key.depth).Perm
      (List.replicate (localSize v) 0 ++ Cascade.promote (xs.map Key.depth) ++
        Cascade.promote (ys.map Key.depth)) := by
  have M (x y : List Key) :
      ((merge x y).map Key.depth).Perm (x.map Key.depth ++ y.map Key.depth) := by
    rw [← List.map_append]
    exact (List.merge_perm_append before).map _
  have E {x t : List Key} {a : List ℕ} (p : (x.map Key.depth).Perm a) :
      ((merge x t).map Key.depth).Perm (a ++ t.map Key.depth) :=
    (M x t).trans (p.append_right _)
  have loc : ((localList v).map Key.depth).Perm (List.replicate (localSize v) 0) := by
    have z := E (t := keys .opt v.opt) (M (keys .pre v.pre) (keys .suf v.suf))
    rw [zero_keys,zero_keys,zero_keys,rep_add,rep_add] at z
    exact z
  rw [← sample_depths .left,← sample_depths .right]
  exact E (E loc)

structure Cell where
  localIndex : BlockIndex
  list : List Key

def makeCell (P : ℕ → ℝ) (l r : ℕ) (xs ys : List Key) : Cell :=
  let v := buildBlock P l r
  ⟨v, augment v xs ys⟩

inductive Tree where
  | leaf (c : Cell)
  | fork (c : Cell) (L R : Tree)

def Tree.root : Tree → Cell
  | .leaf c | .fork c _ _ => c

/-- Preprocessing is independent of the range endpoints and price. -/
def build (P : ℕ → ℝ) (b : ℕ) : ℕ → Tree
  | 0 => .leaf (makeCell P b (b+1) [] [])
  | h+1 =>
    let L := build P b h
    let R := build P (b+2^h) h
    .fork (makeCell P b (b+2^(h+1)) L.root.list R.root.list) L R

private theorem fork_bound {h : ℕ} (v : BlockIndex) {xs ys : List Key}
    (a : Cascade.Catalog (2^h) (xs.map Key.depth))
    (b : Cascade.Catalog (2^h) (ys.map Key.depth))
    (k : localSize v ≤ 3 * 2^(h+1)) :
    Cascade.Catalog (2^(h+1)) ((augment v xs ys).map Key.depth) := by
  have eq : 2^h+2^h = 2^(h+1) := by rw [pow_succ]; omega
  rw [← eq] at k ⊢
  exact Cascade.Catalog.branch a b k (augment_depths v xs ys)

theorem built (P : ℕ → ℝ) (h b : ℕ) :
    let a := (build P b h).root.list
    Mono a ∧ Cascade.Catalog (2^h) (a.map Key.depth) := by
  induction h generalizing b with
  | zero =>
    have bound := local_bound P (show b < b+1 by omega)
    have z := augment_depths (buildBlock P b (b+1)) [] []
    simp [Cascade.promote, Cascade.sample] at z
    simp only [build,Tree.root,makeCell,pow_zero]
    refine ⟨mono_augment (sound_block P (by omega)) .nil .nil,?_⟩
    rw [z]
    exact .leaf _ (by omega)
  | succ h ih =>
    have step : b < b+2^(h+1) := Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
    have bound := local_bound P step
    obtain ⟨lm,lc⟩ := ih b
    obtain ⟨rm,rc⟩ := ih (b+2^h)
    simp only [build,Tree.root,makeCell]
    refine ⟨mono_augment (sound_block P step) lm rm,?_⟩
    rw [Nat.add_sub_cancel_left] at bound
    exact fork_bound _ lc rc bound

/-- Key counts, depth tail and path lengths on the actual construction. -/
theorem stored_budget (P : ℕ → ℝ) (h b d : ℕ) :
    let a := (build P b h).root.list
    a.length ≤ 6*2^h ∧
    2^d * Cascade.deep d (a.map Key.depth) ≤ 6*2^h ∧
    (a.map Key.depth).sum ≤ 6*2^h := by
  have t := (built P h b).2
  exact ⟨by simpa using t.size, t.tail d, t.path_bits⟩

end FormalResearch.Discrete.Offset.Search
