import FormalResearch.Discrete.OffsetDecode
import FormalResearch.Discrete.OffsetRebuild

/-!
# Semantic round trip of the complete logical range representation

The finite type Compressed contains only trees, lists, bits, five-valued
source tags and integer field values. It has no real-valued key, pointer
to an explicit list, or function field. The prefix table is kept separately.

For verification we expand all values simultaneously. This is an equality
of representations, not an instruction to decompress an index to answer
a query. OffsetLookup instead evaluates the same values on demand. Physical
layouts, select tables, word-RAM access and the time/space bounds of that
implementation remain paper arguments.
-/

noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Packed

structure Node where
  records : Local.Code
  origins : Directory.Code
  tags : List Source
  marks : List Bool

inductive Compressed where
  | leaf (c : Node)
  | fork (c : Node) (left right : Compressed)

def Compressed.root : Compressed → Node
  | .leaf c | .fork c _ _ => c

def sub (t : Compressed) : Path → Compressed
  | [] => t
  | side :: path =>
    match t with
    | .leaf c => .leaf c
    | .fork _ L R => sub (if side then R else L) path

def store (P : ℕ → ℝ) (b h : ℕ) : Node :=
  ⟨Local.encode P b h, Directory.encode h (Origins.annotated P b h),
    (build P b h).root.list.map Key.src, mask (build P b h).root.list⟩

def encode (P : ℕ → ℝ) (b : ℕ) : ℕ → Compressed
  | 0 => .leaf (store P b 0)
  | h+1 => .fork (store P b (h+1)) (encode P b h) (encode P (b+2^h) h)

theorem encoded_root (P : ℕ → ℝ) (b h : ℕ) :
    (encode P b h).root = store P b h := by cases h <;> rfl

theorem encoded_sub (P : ℕ → ℝ) (b h : ℕ) (p : Path) :
    let w := Local.address b h p
    sub (encode P b h) p = encode P w.1 w.2 := by
  induction h generalizing b p with
  | zero => cases p <;> rfl
  | succ h ih =>
    cases p with
    | nil => rfl
    | cons side t =>
      cases side <;> simp [encode,sub,Local.address,ih]

theorem source_sub (P : ℕ → ℝ) (b h : ℕ) (p : Path) :
    let w := Local.address b h p
    Origins.follow (build P b h) p = Origins.view (build P w.1 w.2).root := by
  induction h generalizing b p with
  | zero => cases p <;> rfl
  | succ h ih =>
    cases p with
    | nil => rfl
    | cons side t =>
      cases side <;> simp [build,Origins.follow,Local.address,ih]

def cuts (t : Compressed) (p : Path) := (sub t p).root.records.central

theorem cuts_correct (P : ℕ → ℝ) (b h : ℕ) :
    cuts (encode P b h) = Local.atPath P b h := by
  funext p
  rw [cuts,encoded_sub,encoded_root]
  rfl

def bare (P : ℕ → ℝ) (b h : ℕ) (t : Compressed) : Origins.View :=
  ⟨Local.decode P b h t.root.records (cuts t),t.root.tags⟩

theorem bare_correct (P : ℕ → ℝ) (b h : ℕ) :
    bare P b h (encode P b h) = Origins.view (build P b h).root := by
  rw [bare,cuts_correct,encoded_root]
  dsimp only [store]
  rw [Local.decoded]
  cases h <;> rfl

def get (P : ℕ → ℝ) (b h : ℕ) (t : Compressed) (p : Path) :=
  let w := Local.address b h p
  bare P w.1 w.2 (sub t p)

theorem get_correct (P : ℕ → ℝ) (b h : ℕ) :
    get P b h (encode P b h) = Origins.follow (build P b h) := by
  funext p
  rw [get,encoded_sub,bare_correct,source_sub]

def expandRoot (P : ℕ → ℝ) (b h : ℕ) (t : Compressed) : Cell :=
  ⟨(bare P b h t).localIndex,Origins.decode h (get P b h t) t.root.origins⟩

theorem expand_root (P : ℕ → ℝ) (b h : ℕ) :
    expandRoot P b h (encode P b h) = (build P b h).root := by
  rw [expandRoot,bare_correct,get_correct,encoded_root]
  dsimp only [store,Origins.view]
  rw [Origins.decoded]

def expand (P : ℕ → ℝ) (b h : ℕ) : Compressed → Tree
  | .leaf c => .leaf (expandRoot P b h (.leaf c))
  | .fork c L R => .fork (expandRoot P b h (.fork c L R))
      (expand P b (h-1) L) (expand P (b+2^(h-1)) (h-1) R)

/-- Expand exactly the reference cascade: equality of all nodes, lists,
source tags, depths, real activation keys, local intervals and arrays. -/
theorem roundtrip (P : ℕ → ℝ) (b h : ℕ) :
    expand P b h (encode P b h) = build P b h := by
  induction h generalizing b with
  | zero =>
    change Tree.leaf (expandRoot P b 0 (encode P b 0)) = _
    rw [expand_root]
    rfl
  | succ h ih =>
    change Tree.fork (expandRoot P b (h+1) (encode P b (h+1)))
      (expand P b h (encode P b h)) (expand P (b+2^h) h (encode P (b+2^h) h)) = _
    rw [expand_root,ih,ih]
    rfl

/-- Semantic corollary from the raw array with just the endpoint and
capacity conditions. Expansion itself carries no efficiency claim. -/
theorem packed_answer (x : ℕ → ℝ) (α : ℝ) {n h l r : ℕ}
    (size : n ≤ 2^h) (proper : l < r) (inside : r ≤ n) :
    let P := table x n
    let bits := encode P 0 h
    let t := expand P 0 h bits
    let a := query P t h l r α
    let s := a.1.opt
    t.root.list.length ≤ 6*2^h ∧ t.root.list.length.log2+1 ≤ h+3 ∧ a.2 ≤ 4*h+1 ∧
    l ≤ s.1 ∧ Valid r s ∧ ∀ z, l ≤ z.1 → Valid r z →
      let u := adjusted x α s.1 (len s)
      let v := adjusted x α z.1 (len z)
      v ≤ u ∧ (v = u → len s ≤ len z) ∧ (v = u → len s = len z → s.1 ≤ z.1) := by
  dsimp only
  rw [roundtrip]
  exact accelerated_answer x α size proper inside

end FormalResearch.Discrete.Offset.Search.Packed
