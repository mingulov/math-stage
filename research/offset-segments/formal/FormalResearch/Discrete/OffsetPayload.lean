import FormalResearch.Discrete.OffsetStreams

/-!
# Raw bit payload of a complete node

The count includes five source masks, the promotion mask, both variable
field streams with their delimiters, local length masks and crossing data,
all directory high parts and block counts. It does not count select/rank
auxiliaries, tree headers, alignment, the real prefix table or Lean objects.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Storage

def localBits (v : Local.Code) :=
  v.pre.length + v.suf.length + v.opt.length + (Stream.pack v.paths).bits +
    v.central.lengths.length + v.central.starts.length

def fieldBits (h : ℕ) (xs : List Directory.Field) :=
  (Stream.pack (xs.map (Stream.encodeField h))).bits

def nodeBits (h : ℕ) (c : Packed.Node) :=
  localBits c.records + fieldBits h c.origins.fields + c.origins.aux.bits +
    5*c.tags.length + c.marks.length

theorem path_count (P : ℕ → ℝ) (b h : ℕ) :
    (Local.encode P b h).paths.length ≤ 2^h := by
  have t := List.length_filter_le id (Local.bits (2^h) ((Local.winners P b h).map len))
  change Local.ones _ ≤ _ at t
  rw [Local.bit_ones,List.length_map,Local.bit_length (Local.lengths P b h)] at t
  simp only [Local.encode,List.length_map,t]

theorem local_bits (P : ℕ → ℝ) (b h : ℕ) :
    localBits (Local.encode P b h) ≤ 10*2^h := by
  have payload := Local.local_payload P b h
  have total : ((Local.encode P b h).paths.map List.length).sum ≤ 2^h := by
    dsimp only [Local.encode]
    rw [List.map_map]
    exact Local.route_size P b h
  have cnt := path_count P b h
  have z : 0 < 2^h := Nat.pow_pos (by decide)
  dsimp only at payload
  rw [localBits,Stream.cost]
  omega

private theorem sum_scale (xs : List Directory.Field) (h : ℕ) :
    ((xs.map (Stream.encodeField h)).map List.length).sum =
      4*(xs.map (fun f => f.path.length)).sum := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons,List.sum_cons,ih,Stream.width,Nat.mul_add]

theorem field_depths (P : ℕ → ℝ) (b h : ℕ) :
    (Directory.encode h (Origins.annotated P b h)).fields.map (fun f => f.path.length) =
      (build P b h).root.list.map Key.depth := by
  rw [← Origins.projected]
  unfold Directory.encode
  apply List.ext_getElem
  · simp
  intro i hi hj
  have pos : i < (Origins.annotated P b h).length := by simpa using hj
  have ht := (Origins.ordering P b h).2.2 _ (List.getElem_mem pos)
  simp only [List.getElem_map,List.getElem_mapIdx]
  unfold Directory.field
  split_ifs <;> simp_all only

theorem field_bits (P : ℕ → ℝ) (b h : ℕ) :
    fieldBits h (Directory.encode h (Origins.annotated P b h)).fields ≤ 55*2^h := by
  have e := field_depths P b h
  have count := congrArg List.length e
  simp only [List.length_map] at count
  have n := stored_budget P h b 0
  have z : 0 < 2^h := Nat.pow_pos (by decide)
  dsimp only at n
  rw [fieldBits,Stream.cost,List.length_map,sum_scale,e]
  omega

theorem mask_length (xs : List Key) : (mask xs).length = xs.length := by
  induction xs using mask.induct with
  | case1 | case2 => rfl
  | case3 a b t ih => simp only [mask,List.length_cons,ih]

theorem node_bits (P : ℕ → ℝ) (b h : ℕ) :
    nodeBits h (Packed.store P b h) ≤ 137*2^h := by
  have a := local_bits P b h
  have c := field_bits P b h
  have d := Directory.directory_bits P b h
  have e := (stored_budget P h b 0).1
  simp only [nodeBits,Packed.store,List.length_map,mask_length]
  omega

end FormalResearch.Discrete.Offset.Search.Storage
