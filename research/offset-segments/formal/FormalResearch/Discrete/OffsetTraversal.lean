import FormalResearch.Discrete.OffsetTariffs

/-!
# Charged traversal of the flattened index

No recursive algorithm runs on a decoded tree. The first call is on
array slot zero. At each split visit one child or both, and pay for a
separate bridge to each visited child. A full cover stops immediately.
-/
noncomputable section
namespace FormalResearch.Discrete.Offset.Search.RAM

open Words
variable {b : ℕ} {t : Image b} {j h a : ℕ} {P : ℕ → ℝ}

abbrev Trace := (Summary × ℕ) × ℕ

def cover (x : Summary) : Trace :=
  ((x,1), Charge.control + Charge.summary)

def one (cost : ℕ) (x : Trace) : Trace :=
  ((x.1.1,x.1.2+1),Charge.control + cost + x.2)

def both (P : ℕ → ℝ) (α : ℝ) (l r costL costR : ℕ) (x y : Trace) : Trace :=
  ((combine P α l r x.1.1 y.1.1,x.1.2+y.1.2+1),
   Charge.control + costL + costR + x.2 + y.2 + Charge.join)

def visit (P : ℕ → ℝ) (t : Image b) (α : ℝ) (j a : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Trace
  | 0, _, _, z => cover (summary t j a 0 z)
  | h+1, l, r, z =>
    if l = a ∧ r = a + 2^(h+1) then cover (summary t j a (h+1) z) else
    let m := a + 2^h
    let L := j+1
    let R := j+2^(h+1)
    if r ≤ m then
      let x := bridge P t α j z .left L a h
      one x.2 (visit P t α L a h l r x.1)
    else if m ≤ l then
      let y := bridge P t α j z .right R m h
      one y.2 (visit P t α R m h l r y.1)
    else
      let x := bridge P t α j z .left L a h
      let y := bridge P t α j z .right R m h
      both P α l r x.2 y.2 (visit P t α L a h l m x.1) (visit P t α R m h m r y.1)

def Tracks (x : Trace) (y : Summary × ℕ) :=
  x.1 = y ∧ x.2 ≤ y.2*Charge.visit

theorem cover_ok (x : Summary) : Tracks (cover x) (x,1) := by
  exact ⟨rfl,by change Charge.control + Charge.summary ≤ 1*Charge.visit
                rw [Nat.one_mul,Charge.visit]; omega⟩

theorem one_ok {x : Trace} {y : Summary × ℕ} {c : ℕ}
    (small : c ≤ Charge.bridge) (ok : Tracks x y) :
    Tracks (one c x) (y.1,y.2+1) := by
  obtain ⟨eq,budget⟩ := ok
  simp only [Tracks,one,eq,Nat.succ_mul,eq_self,true_and]
  have : Charge.control + c ≤ Charge.visit := by rw [Charge.visit]; omega
  omega

theorem both_ok {x y : Trace} {u v : Summary × ℕ} {c d : ℕ}
    (P : ℕ → ℝ) (α : ℝ) (l r : ℕ) (L : c ≤ Charge.bridge) (R : d ≤ Charge.bridge)
    (left : Tracks x u) (right : Tracks y v) :
    Tracks (both P α l r c d x y) (combine P α l r u.1 v.1,u.2+v.2+1) := by
  obtain ⟨eq,budget⟩ := left
  obtain ⟨eq',budget'⟩ := right
  simp only [Tracks,both,eq,eq',Nat.add_mul,Nat.one_mul,eq_self,true_and]
  have : Charge.control + c + d + Charge.join ≤ Charge.visit := by rw [Charge.visit]; omega
  omega

theorem visit_ok (hb : 0 < b) (wide : 4*h ≤ block b)
    (ok : At t j h (Wire.encode P a h)) (α : ℝ) (l r z : ℕ) :
    Tracks (visit P t α j a h l r z) (Wire.visit P α a h l r z (Wire.encode P a h)) := by
  induction h generalizing j a l r z with
  | zero =>
    rw [visit,Wire.visit,summary_ok hb wide ok]
    apply cover_ok
  | succ h ih =>
    have small : 4*h ≤ block b := by omega
    have nil : skip h [] = 0 := by cases h <;> rfl
    have left : At t (j+1) h (Wire.encode P a h) := by
      simpa only [skip,nil,Nat.add_zero,List.length_singleton,Nat.add_sub_cancel,Wire.encode,Wire.sub,
        Bool.false_eq_true,↓reduceIte] using ok.down [false]
    have right : At t (j+2^(h+1)) h (Wire.encode P (a+2^h) h) := by
      simpa only [skip,nil,Nat.add_zero,List.length_singleton,Nat.add_sub_cancel,Wire.encode,Wire.sub,
        ↓reduceIte] using ok.down [true]
    obtain ⟨ex,cx⟩ := bridge_ok hb small ok left α z .left
    obtain ⟨ey,cy⟩ := bridge_ok hb small ok right α z .right
    rw [visit,Wire.visit]
    dsimp only
    split_ifs
    · rw [summary_ok hb wide ok]
      apply cover_ok
    · rw [ex]
      exact one_ok cx (ih small left _ _ _)
    · rw [ey]
      exact one_ok cy (ih small right _ _ _)
    · rw [ex,ey]
      exact both_ok P α l r cx cy (ih small left _ _ _) (ih small right _ _ _)

def answer (P : ℕ → ℝ) (t : Image b) (h l r : ℕ) (α : ℝ) : Wire.Report × ℕ :=
  let q := initial P t h α
  let z := visit P t α 0 0 h l r q.1
  let s := z.1.1.opt
  (⟨value P α s,s,z.1.2⟩,Charge.control + q.2 + z.2 + Charge.score)

theorem answer_ok (hb : 0 < b) (wide : 4*h ≤ block b)
    (ok : At t 0 h (Wire.encode P 0 h)) (l r : ℕ) (α : ℝ) :
    let v := answer P t h l r α
    let u := Wire.encode P 0 h
    let w := Wire.answer P h u l r α
    v.1 = w ∧ v.2 ≤ 2*Charge.control + (u.root.source.pre.length.log2+1)*Charge.bisect +
      w.visits*Charge.visit + Charge.score := by
  obtain ⟨i,c⟩ := initial_ok hb wide ok α
  obtain ⟨z,d⟩ := visit_ok hb wide ok α l r (Wire.initial P h (Wire.encode P 0 h) α)
  simp only [answer,Wire.answer,Wire.search,i,z,eq_self,true_and]
  omega

end FormalResearch.Discrete.Offset.Search.RAM
