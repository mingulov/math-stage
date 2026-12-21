import FormalResearch.Discrete.OffsetFinite

/-!
# One simultaneous scatter instead of a scan for every (origin, block)

The dictionary is addressed by (path, floor(position / 4^depth)).
Only nonempty shallow paths are updated. Each cell has a length and
an append-only slot sequence. This extensional update is implemented
by a single-owner array write and a constant-time queue append. The
previous length is exactly the within-block rank needed by the field.
-/

namespace FormalResearch.Discrete.Offset.Search.Scatter
open Directory

def live (h : ℕ) (p : Path) := p ≠ [] ∧ 2*p.length ≤ h
instance (h : ℕ) (p : Path) : Decidable (live h p) := by unfold live; infer_instance

abbrev Buckets := Path → ℕ → List ℕ

def blank : Buckets := fun _ _ => []

def put (h : ℕ) (a : Buckets) (i : ℕ) (x : Row) : Buckets :=
  if live h x.path then
    let j := i / 4^x.path.length
    fun p k => if p = x.path ∧ k = j then a p k ++ [x.slot] else a p k
  else a

def readField (h : ℕ) (a : Buckets) (i : ℕ) (x : Row) : Field :=
  if x.path = [] then ⟨[],0,0⟩
  else if h < 2*x.path.length then ⟨x.path,0,x.slot⟩
  else ⟨x.path,(a x.path (i/4^x.path.length)).length,x.slot%2^x.path.length⟩

def tile (w j : ℕ) (xs : List Row) := (xs.drop (w*j)).take w

def Good (h : ℕ) (xs : List Row) (a : Buckets) :=
  ∀ p, live h p → ∀ j, a p j = slots p (tile (4^p.length) j xs)

theorem initial (h : ℕ) : Good h [] blank := by simp [Good,blank,slots,tile]

theorem tile_end (xs : List Row) (w : ℕ) (hw : 0 < w) :
    tile w (xs.length / w) xs = previous w xs.length xs := by
  have step := Nat.div_add_mod xs.length w
  have rem := Nat.mod_lt xs.length hw
  have size : (xs.drop (w*(xs.length / w))).length = xs.length % w := by
    rw [List.length_drop]; omega
  rw [tile,previous,List.take_of_length_le (size.le.trans rem.le),List.take_of_length_le size.le]

theorem tile_step (xs : List Row) (x : Row) (w j : ℕ) (hw : 0 < w) :
    tile w j (xs++[x]) =
      if j = xs.length/w then tile w j xs ++ [x] else tile w j xs := by
  unfold tile
  rcases Nat.lt_trichotomy j (xs.length/w) with before|same|after
  · have t := (Nat.le_div_iff_mul_le hw).mp (Nat.succ_le_of_lt before)
    rw [Nat.succ_mul,Nat.mul_comm j] at t
    rw [if_neg before.ne,List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · have t := Nat.div_add_mod xs.length w
    have r := Nat.mod_lt xs.length hw
    subst j
    rw [if_pos rfl,List.drop_append_of_le_length (by omega),
      List.take_of_length_le (by rw [List.length_append,List.length_drop,List.length_singleton]; omega),
      List.take_of_length_le (by rw [List.length_drop]; omega)]
  · have t := (Nat.div_lt_iff_lt_mul hw).mp after
    rw [Nat.mul_comm] at t
    rw [if_neg after.ne',List.drop_eq_nil_of_le (by rw [List.length_append,List.length_singleton]; omega),
      List.drop_eq_nil_of_le (by omega)]

theorem put_ok {h : ℕ} {a : Buckets} {xs : List Row} (ok : Good h xs a) (x : Row) :
    Good h (xs++[x]) (put h a xs.length x) := by
  intro p valid j
  rw [tile_step _ _ _ _ (Nat.pow_pos (by decide))]
  by_cases same : x.path = p
  · subst p
    simp only [put,if_pos valid,true_and,ok _ valid]
    split <;> simp [slots]
  · have other := Ne.symm same
    have prior := ok p valid j
    simp only [put]
    split_ifs <;> simp_all [slots]

theorem read_ok {h : ℕ} {a : Buckets} {xs : List Row} (ok : Good h xs a) (x : Row) (ys : List Row) :
    readField h a xs.length x = field h (xs++x::ys) xs.length x := by
  unfold readField field
  split
  · rfl
  · next nz =>
    split
    · rfl
    · next z =>
      have valid : live h x.path := ⟨nz,by omega⟩
      have t := Nat.div_add_mod xs.length (4^x.path.length)
      rw [ok _ valid,tile_end _ _ (Nat.pow_pos (by decide))]
      unfold inside previous
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]

structure Result where
  data : Buckets
  fields : List Field
  steps : ℕ

def scan (h : ℕ) (a : Buckets) (i : ℕ) : List Row → Result
  | [] => ⟨a,[],0⟩
  | x :: t =>
    let f := readField h a i x
    let r := scan h (put h a i x) (i+1) t
    ⟨r.data,f::r.fields,r.steps+1⟩

theorem scan_ok {h : ℕ} {a : Buckets} (xs ys : List Row) (ok : Good h xs a) :
    let r := scan h a xs.length ys
    Good h (xs++ys) r.data ∧
    r.fields = ys.mapIdx (fun i => field h (xs++ys) (xs.length+i)) ∧
    r.steps = ys.length := by
  induction ys generalizing xs a with
  | nil => simpa [scan] using ok
  | cons x ys ih =>
    obtain ⟨d,f,t⟩ := ih (xs++[x]) (put_ok ok x)
    simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton]
      at d f t
    simp only [scan,read_ok ok x ys,List.mapIdx_cons,List.length_cons,d,t,Nat.add_zero,
      List.cons.injEq]
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using f

def count (w n : ℕ) := if n = 0 then 0 else (n-1)/w + 1

theorem count_step {w n : ℕ} (hw : 0 < w) (hn : 0 < n) :
    count w n = count w (n-w) + 1 := by
  by_cases small : n ≤ w
  · simp [count,Nat.sub_eq_zero_of_le small,hn.ne',Nat.div_eq_of_lt (by omega : n-1 < w)]
  · have ne : n-w ≠ 0 := by omega
    rw [count,count,if_neg hn.ne',if_neg ne,Nat.div_eq_sub_div hw (by omega : w ≤ n-1),
      show n-1-w = n-w-1 by omega]

theorem chunks_tiles (xs : List Row) (w fuel : ℕ) (hw : 0 < w) (enough : xs.length ≤ fuel) :
    chunks w xs fuel = (List.range (count w xs.length)).map (fun j => tile w j xs) := by
  induction fuel generalizing xs with
  | zero =>
    have : xs = [] := by simpa using enough
    simp [chunks,this,count]
  | succ k ih =>
    rw [chunks]
    split
    · next emp => simp [List.isEmpty_iff.mp emp,count]
    · next ne =>
      have pos : 0 < xs.length := by
        have nz := mt List.isEmpty_iff.mpr ne
        exact List.length_pos_iff.mpr nz
      rw [ih _ (by rw [List.length_drop]; omega),List.length_drop,count_step hw pos,
        List.range_succ_eq_map,List.map_cons,List.map_map]
      simp only [tile,Nat.mul_zero,List.drop_zero,Function.comp_def,List.drop_drop,Nat.mul_succ,
        Nat.add_comm]

def bins (n : ℕ) (a : Buckets) (p : Path) :=
  (List.range (count (4^p.length) n)).map (a p)

theorem bins_ok {h : ℕ} {a : Buckets} {xs : List Row} (ok : Good h xs a)
    (p : Path) (v : live h p) : bins xs.length a p = groups p xs := by
  rw [bins,groups,chunks_tiles _ _ _ (Nat.pow_pos (by decide)) le_rfl,List.map_map]
  exact List.map_congr_left (fun i _ => ok p v i)

def makeEntry (n : ℕ) (a : Buckets) (p : Path) : Entry :=
  if p = [] then ⟨[],[]⟩ else
    let z := bins n a p
    ⟨Slots.markers z,Slots.high (2^p.length) z⟩

def makeTable (n : ℕ) (a : Buckets) (p : Path) : ℕ → Directory.Table
  | 0 => .node (makeEntry n a p) .empty .empty
  | d+1 => .node (makeEntry n a p) (makeTable n a (p++[false]) d)
      (makeTable n a (p++[true]) d)

theorem table_ok {h : ℕ} {a : Buckets} {xs : List Row} (ok : Good h xs a)
    (p : Path) (d : ℕ) (fit : 2*(p.length+d) ≤ h) :
    makeTable xs.length a p d = Directory.table xs p d := by
  have eq : makeEntry xs.length a p = payload xs p := by
    unfold makeEntry payload
    split
    · rfl
    · next ne => rw [bins_ok ok p ⟨ne,by omega⟩]; rfl
  induction d generalizing p with
  | zero => rw [makeTable,Directory.table,eq]
  | succ d ih =>
    rw [makeTable,Directory.table,eq]
    have sub (side : Bool) : makeTable xs.length a (p++[side]) d =
        Directory.table xs (p++[side]) d := by
      have small : 2*((p++[side]).length+d) ≤ h := by simp; omega
      apply ih _ small
      unfold makeEntry payload
      split
      · rfl
      · next ne => rw [bins_ok ok _ ⟨ne,by omega⟩]; rfl
    rw [sub,sub]

def run (h : ℕ) (xs : List Row) : Code × ℕ :=
  let r := scan h blank 0 xs
  (⟨r.fields,makeTable xs.length r.data [] (h/2)⟩,r.steps)

theorem run_ok (h : ℕ) (xs : List Row) :
    run h xs = (Directory.encode h xs,xs.length) := by
  obtain ⟨ok,fs,steps⟩ := scan_ok [] xs (initial h)
  simp only [List.nil_append,List.length_nil,Nat.zero_add] at ok fs steps
  simp only [run,Directory.encode,steps,fs,table_ok ok [] (h/2) (by simp; omega)]

/-- Addressed counters are in range and padded slots in the last tile
are never written. Each shallow entry has exactly one count marker
per bucket, so Directory.directory_bits pays even for empty buckets. -/
theorem valid_address (xs : List Row) (i : ℕ) (hi : i < xs.length) (p : Path) :
    i / 4^p.length < count (4^p.length) xs.length := by
  rw [count,if_neg (by omega)]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

theorem counters_paid (xs : List Row) (p : Path) (ne : p ≠ []) :
    count (4^p.length) xs.length + (slots p xs).length =
      (payload xs p).counts.length := by
  rw [payload,if_neg ne]
  simp only [entry,Slots.marker_size,groups_flat]
  rw [groups,chunks_tiles _ _ _ (Nat.pow_pos (by decide)) le_rfl]
  simp

end FormalResearch.Discrete.Offset.Search.Scatter
