import FormalResearch.Discrete.OffsetScatter

/-!
# Single-owner buckets with cached lengths

Refine the scatter specification. Each valid array slot is a counter
and a stack head. A hit reads the old counter and prepends one item in
constant time, never traversing an existing list. The one final traversal
of each stack is in reverse order of insertion, so reverse it once before
emitting the unary and high streams. The functions here describe array
states extensionally; use an ordinary, ephemeral array for Store.
-/
namespace FormalResearch.Discrete.Offset.Search.Queues
open Directory

structure Bucket where
  used : ℕ
  stack : List ℕ

abbrev Store := Path → ℕ → Bucket

def empty : Store := fun _ _ => ⟨0,[]⟩

def freeze (s : Store) : Scatter.Buckets := fun p k => (s p k).stack.reverse

def Sized (s : Store) := ∀ p k, (s p k).used = (s p k).stack.length

def update (s : Store) (p : Path) (k v : ℕ) : Store :=
  let old := s p k
  fun q j => if q = p ∧ j = k then ⟨old.used+1,v::old.stack⟩ else s q j

def push (h : ℕ) (s : Store) (i : ℕ) (x : Row) : Store :=
  if Scatter.live h x.path then
    update s x.path (i/4^x.path.length) x.slot
  else s

theorem push_ok {s : Store} (size : Sized s) (h i : ℕ) (x : Row) :
    Sized (push h s i x) ∧ freeze (push h s i x) = Scatter.put h (freeze s) i x := by
  unfold Sized at size
  constructor
  · intro p k
    by_cases active : Scatter.live h x.path <;>
      by_cases same : p = x.path ∧ k = i / 4^x.path.length <;>
      simp only [push,active,↓reduceIte,update,same,size,true_and,List.length_cons]
  · funext p k
    by_cases active : Scatter.live h x.path
    · by_cases same : p = x.path ∧ k = i / 4^x.path.length
      · obtain ⟨rfl,rfl⟩ := same
        simp [push,active,freeze,Scatter.put,update]
      · simp [push,active,freeze,Scatter.put,update,same]
    · simp [push,active,freeze,Scatter.put]

def read (h : ℕ) (s : Store) (i : ℕ) (x : Row) : Field :=
  if x.path = [] then ⟨[],0,0⟩
  else if h < 2*x.path.length then ⟨x.path,0,x.slot⟩
  else ⟨x.path,(s x.path (i/4^x.path.length)).used,x.slot%2^x.path.length⟩

theorem read_ok {s : Store} (size : Sized s) (h i : ℕ) (x : Row) :
    read h s i x = Scatter.readField h (freeze s) i x := by
  unfold Sized at size
  simp only [read,Scatter.readField,freeze,List.length_reverse,size]

structure Result where
  data : Store
  fields : List Field
  steps : ℕ

def sweep (h : ℕ) (s : Store) (i : ℕ) : List Row → Result
  | [] => ⟨s,[],0⟩
  | x :: t =>
    let f := read h s i x
    let r := sweep h (push h s i x) (i+1) t
    ⟨r.data,f::r.fields,r.steps+1⟩

def view (q : Result) : Scatter.Result := ⟨freeze q.data,q.fields,q.steps⟩

theorem sweep_ok {s : Store} (size : Sized s) (h i : ℕ) (xs : List Row) :
    view (sweep h s i xs) = Scatter.scan h (freeze s) i xs := by
  induction xs generalizing s i with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨good,eq⟩ := push_ok size h i x
    rw [sweep,Scatter.scan,← eq,← ih good (i+1),read_ok size]
    rfl

def run (h : ℕ) (xs : List Row) : Code × ℕ :=
  let r := sweep h empty 0 xs
  (⟨r.fields,Scatter.makeTable xs.length (freeze r.data) [] (h/2)⟩,r.steps)

theorem run_ok (h : ℕ) (xs : List Row) :
    run h xs = (Directory.encode h xs,xs.length) := by
  have init : Sized empty := by intro p k; rfl
  have blank : freeze empty = Scatter.blank := rfl
  rw [← Scatter.run_ok,Scatter.run,← blank,← sweep_ok init]
  rfl

end FormalResearch.Discrete.Offset.Search.Queues
