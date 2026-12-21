import FormalResearch.Discrete.OffsetHome

/-!
# Local catalogs without stored reals or endpoint arrays

Recover every unrestricted interval from its length, address and the
crossing record at that address. Recover the anchored intervals by length.
In all three cases reconstruct the exact real activations from adjacent
entries, using no real numbers other than the prefix function.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Local

structure Code where
  pre : List Bool
  suf : List Bool
  opt : List Bool
  paths : List Path
  central : Crossings

def encode (P : ℕ → ℝ) (b h : ℕ) : Code :=
  let v := buildBlock P b (b+2^h)
  let m := b + 2^h - b
  let xs := winners P b h
  ⟨edgeMask m v.pre, edgeMask m v.suf, bits m (xs.map len),
    xs.map (fun x => route b x h), crossing P b h⟩

def relative (b : ℕ) (s : Segment) : Segment := (s.1-b,s.2-b)

def intervals (get : Path → Crossings) (b h : ℕ) (c : Code) :=
  List.zipWith (interval get b h) (widths (2^h) c.opt) c.paths

def decode (P : ℕ → ℝ) (b h : ℕ) (c : Code) (get : Path → Crossings) : BlockIndex :=
  ⟨anchoredDecode P b (b+2^h) true c.pre,anchoredDecode P b (b+2^h) false c.suf,
    restore (fun i => P (i+b)) ((intervals get b h c).map (relative b))⟩

private theorem zip_back (P : ℕ → ℝ) (b h : ℕ) (xs : List Segment)
    (inside : ∀ a ∈ xs, a ∈ winners P b h) :
    List.zipWith (interval (atPath P b h) b h) (xs.map len)
      (xs.map (fun x => route b x h)) = xs := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    rw [List.forall_mem_cons] at inside
    rw [List.map_cons,List.map_cons,List.zipWith_cons_cons,interval_correct inside.1,
      ih inside.2]

theorem intervals_correct (P : ℕ → ℝ) (b h : ℕ) :
    intervals (atPath P b h) b h (encode P b h) = winners P b h := by
  dsimp only [intervals,encode]
  rw [Nat.add_sub_cancel_left, bit_widths (lengths P b h)]
  exact zip_back P b h _ (fun _ x => x)

theorem restore_opt (P : ℕ → ℝ) (b h : ℕ) :
    restore (fun i => P (i+b)) ((winners P b h).map (relative b)) =
      (buildBlock P b (b+2^h)).opt := by
  have inv : relative b ∘ global b = id := by
    funext a
    simp [relative,global]
  rw [winners,List.map_map,inv,List.map_id]
  exact restore_correct (all_offsets_envelope (fun i => P (i+b)) (b+2^h-b)
    (by have z : 0 < 2^h := Nat.pow_pos (by decide); omega)).1

theorem decoded (P : ℕ → ℝ) (b h : ℕ) :
    decode P b h (encode P b h) (atPath P b h) = buildBlock P b (b+2^h) := by
  have pos : b < b+2^h := Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
  rw [decode,intervals_correct,restore_opt]
  have pre :
      anchoredDecode P b (b+2^h) true (encode P b h).pre =
        (buildBlock P b (b+2^h)).pre := anchored_decode P true pos
  have suf :
      anchoredDecode P b (b+2^h) false (encode P b h).suf =
        (buildBlock P b (b+2^h)).suf := anchored_decode P false pos
  rw [pre,suf]

private theorem anchored_storage (P : ℕ → ℝ) {l r : ℕ} (s : Bool) (h : l < r) :
    (edgeMask (r-l) (anchoredIndex P l r s)).length = r-l := by
  obtain ⟨q,well,eq⟩ := good_anchored P s h
  have good : Good (anchoredIndex P l r s) := ⟨P,q,well,eq⟩
  apply bit_length
  rw [Bounded,List.pairwise_map,List.forall_mem_map]
  refine ⟨decreasing good,?_⟩
  intro a ha
  obtain ⟨α,win⟩ := attained good ha
  have z := anchoredIndex_correct P α s h
  dsimp only at z
  rw [win] at z
  unfold len
  cases s
  · have := z.1; have := z.2.1; have := z.2.2.1; omega
  · have := z.1; have := z.2.1.1; have := z.2.1.2; omega

/-- Count the mathematical payload before rank/select support and path
delimiters, not the storage of the Lean terms. -/
theorem local_payload (P : ℕ → ℝ) (b h : ℕ) :
    let c := encode P b h
    c.pre.length + c.suf.length + c.opt.length + (c.paths.map List.length).sum +
      c.central.lengths.length + c.central.starts.length ≤ 7 * 2^h := by
  have pos : b < b+2^h := Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
  have pre : (encode P b h).pre.length = b+2^h-b := anchored_storage P true pos
  have suf : (encode P b h).suf.length = b+2^h-b := anchored_storage P false pos
  have opt : (encode P b h).opt.length = 2^h := by
    dsimp only [encode]; rw [Nat.add_sub_cancel_left,bit_length (lengths P b h)]
  have len : ((encode P b h).paths.map List.length).sum ≤ 2^h := by
    dsimp only [encode]; rw [List.map_map]; exact route_size P b h
  obtain ⟨cut,starts⟩ := crossing_storage P b h
  intro c
  rw [pre,suf,opt]
  change _ + ((encode P b h).paths.map List.length).sum +
    (crossing P b h).lengths.length + (crossing P b h).starts.length ≤ 7*2^h
  omega

end FormalResearch.Discrete.Offset.Search.Local
