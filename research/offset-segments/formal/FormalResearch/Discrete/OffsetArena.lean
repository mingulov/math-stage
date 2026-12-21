import FormalResearch.Discrete.OffsetSchedule
import FormalResearch.Discrete.OffsetCapacity

/-!
# Single-arena construction

Reserve the final preorder array once; fill it in postorder. The logical
tree and the flattening are specifications only. Each slot is filled once
from a still-local Stage. Child work buffers need not be materialized as
part of the returned image.
-/
noncomputable section
namespace FormalResearch.Discrete.Offset.Search.RAM
open Words

variable {b : ℕ}

structure Filled (b : ℕ) where
  data : Image b
  rows : List Row
  work : ℕ
  peak : ℕ

def slots (h : ℕ) := 2*2^h - 1

def fill (P : ℕ → ℝ) (a : ℕ) : ℕ → Image b → ℕ → Filled b
  | 0,t,j =>
    let z := step P a 0 [] []
    ⟨t.setIfInBounds j (node b z.cell),z.rows,1+z.ticks,1+z.ticks⟩
  | h+1,t,j =>
    let l := fill P a h t (j+1)
    let r := fill P (a+2^h) h l.data (j+2^(h+1))
    let z := step P a (h+1) l.rows r.rows
    ⟨r.data.setIfInBounds j (node b z.cell),z.rows,
     1+l.work+r.work+z.ticks,
     1+max l.peak (max (l.rows.length+r.peak)
                         (l.rows.length+r.rows.length+z.ticks))⟩

private theorem reserve (b h : ℕ) :
    List.replicate (slots (h+1)) (blank b) =
      blank b :: (List.replicate (slots h) (blank b) ++ List.replicate (slots h) (blank b)) := by
  have pos : 0 < 2^h := Nat.pow_pos (by decide)
  have size : slots (h+1) = slots h + slots h + 1 := by unfold slots; rw [pow_succ]; omega
  rw [size,List.replicate_succ,List.replicate_append_replicate]

private theorem put {t : Image b} {j : ℕ} (p q : List (Node b))
    (start : j = p.length) (gap : t.toList = p ++ (blank b :: q)) (z : Node b) :
    (t.setIfInBounds j z).toList = p ++ (z :: q) := by
  rw [Array.toList_setIfInBounds,gap,start,List.set_append_right _ _ le_rfl,
    Nat.sub_self,List.set_cons_zero]

/-- With arbitrary prefix and suffix already allocated, overwrite
precisely the reserved blank interval, keep the same temporary output
and charge the same schedule as in the inductive analysis. -/
theorem fill_ok (P : ℕ → ℝ) (a h : ℕ) (t : Image b) (j : ℕ) (p q : List (Node b))
    (start : j = p.length)
    (gap : t.toList = p ++ (List.replicate (slots h) (blank b) ++ q)) :
    let v := fill P a h t j
    let u := execute P a h
    v.data.toList = p ++ (flatten b u.data ++ q) ∧ v.rows = u.rows ∧
    v.work = u.work ∧ v.peak = u.peak := by
  induction h generalizing j t a p q with
  | zero =>
    exact ⟨put p q start gap _,rfl,rfl,rfl⟩
  | succ h ih =>
    let empty := List.replicate (slots h) (blank b)
    let pre := p ++ [blank b]
    have left : t.toList = pre ++ (empty ++ (empty ++ q)) := by
      rw [gap,reserve]
      simp only [pre,empty,List.append_assoc,List.cons_append,List.nil_append]
    obtain ⟨ld,lr,lw,lp⟩ := ih a t (j+1) pre (empty ++ q) (by simp [pre,start]) left
    let filled := flatten b (execute P a h).data
    have length : filled.length + 1 = 2^(h+1) := by
      rw [show filled = _ from rfl,flatten_size,(execute_ok P a h).2.1,pow_succ']
      exact (Wire.bit_budget P a h).2.2
    have mid : j+2^(h+1) = (pre ++ filled).length := by
      rw [List.length_append,show pre.length = p.length+1 by simp [pre]]
      omega
    obtain ⟨rd,rr,rw',rp⟩ := ih (a+2^h) (fill P a h t (j+1)).data
      (j+2^(h+1)) (pre ++ filled) q mid (by rw [List.append_assoc]; exact ld)
    simp only [fill,execute,lr,rr,lw,rw',lp,rp,flatten]
    refine ⟨?_,trivial,trivial,trivial⟩
    apply put _ _ start
    rw [rd]
    simp [pre,filled,List.append_assoc]

def build (b : ℕ) (P : ℕ → ℝ) (h : ℕ) :=
  fill P 0 h (Array.replicate (slots h) (blank b)) 0

theorem build_ok (b : ℕ) (P : ℕ → ℝ) (h : ℕ) :
    let v := build b P h
    v.data = (flatten b (Wire.encode P 0 h)).toArray ∧
    v.work ≤ 1401*((h+1)*2^h) ∧ v.peak ≤ 1407*2^h := by
  obtain ⟨data,_,work,peak⟩ := fill_ok P 0 h (Array.replicate (slots h) (blank b)) 0 [] []
    rfl (by simp)
  obtain ⟨_,eq,w,s⟩ := execute_ok P 0 h
  simp only [eq,List.nil_append,List.append_nil] at data
  simp only [build,work,peak]
  exact ⟨Array.toList_inj.mp (by rw [List.toList_toArray]; exact data),w,s⟩

end FormalResearch.Discrete.Offset.Search.RAM
