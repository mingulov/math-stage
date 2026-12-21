import FormalResearch.Discrete.OffsetWordStreams

/-!
# Preorder direct addressing of both complete trees

In preorder a left edge adds 1 and a right edge at height h adds 2^h.
In closed form the skip is popcount of the complemented path plus
the path's binary value shifted by h+1-depth. No path-indexed function
or node pointers need to be retained. Overshooting paths clamp to a leaf.
-/
noncomputable section
namespace FormalResearch.Discrete.Offset.Search.Words

def skip : ℕ → Path → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | h+1, side::p => (if side then 2^(h+1) else 1) + skip h p

def code : Path → ℕ
  | [] => 0
  | side :: p => (if side then 2^p.length else 0) + code p

def zeros (p : Path) := (p.filter (!·)).length

theorem skip_eq {h : ℕ} (p : Path) (fits : p.length ≤ h) :
    skip h p = zeros p + code p * 2^(h+1-p.length) := by
  induction h generalizing p with
  | zero =>
    have : p = [] := by simpa using fits
    simp [this,skip,zeros,code]
  | succ h ih =>
    cases p with
    | nil => simp [skip,zeros,code]
    | cons x t =>
      have len : t.length ≤ h := Nat.le_of_succ_le_succ fits
      have pow : (2:ℕ)^t.length * 2^(h+1-t.length) = 2^(h+1) := by
        rw [←pow_add,Nat.add_sub_of_le (by omega)]
      rw [skip,ih _ len,code,List.length_cons,Nat.succ_sub_succ_eq_sub]
      cases x <;> simp only [zeros,List.filter_cons,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,↓reduceIte,List.length_cons,Nat.add_mul,Nat.zero_mul,pow] <;> omega

theorem address_eq (a h : ℕ) (p : Path) (fits : p.length ≤ h) :
    Local.address a h p = (a + code p * 2^(h-p.length), h-p.length) := by
  induction h generalizing a p with
  | zero =>
    have : p = [] := by simpa using fits
    simp [this,Local.address,code]
  | succ h ih =>
    cases p with
    | nil => simp [Local.address,code]
    | cons x t =>
      have len : t.length ≤ h := Nat.le_of_succ_le_succ fits
      have pow : (2:ℕ)^t.length * 2^(h-t.length) = 2^h := by
        rw [←pow_add,Nat.add_sub_of_le len]
      have step (v : ℕ) := ih v t len
      cases x <;> simp only [Local.address,Nat.succ_ne_zero,↓reduceIte,Bool.false_eq_true,
        Nat.sub_zero,step,code,List.length_cons,Nat.succ_sub_succ_eq_sub,
        Nat.add_mul,pow,Nat.add_assoc,Nat.zero_add]

theorem address_height (a h : ℕ) (p : Path) :
    (Local.address a h p).2 = h - p.length := by
  induction h generalizing a p with
  | zero => cases p <;> simp [Local.address]
  | succ h ih => cases p <;> simp [Local.address,ih]

theorem skip_append (h : ℕ) (p q : Path) :
    skip h (p++q) = skip h p + skip (h-p.length) q := by
  induction h generalizing p with
  | zero => simp [skip]
  | succ h ih => cases p <;> simp [skip,ih,Nat.add_assoc]

theorem sub_append (t : Wire.Image) (p q : Path) :
    Wire.sub t (p++q) = Wire.sub (Wire.sub t p) q := by
  induction p generalizing t with
  | nil => rfl
  | cons side p ih =>
    cases t with
    | leaf c => cases q <;> rfl
    | fork c l r => exact ih _

variable {b : ℕ}

structure Pair (b : ℕ) where
  counts : Tape b
  high : Tape b

def pair (b : ℕ) (e : Directory.Entry) : Pair b := ⟨pack b e.counts,pack b e.high⟩

def rows (b : ℕ) : Directory.Table → List (Pair b)
  | .empty => []
  | .node e l r => pair b e :: (rows b l ++ rows b r)

theorem rows_size (b : ℕ) (t : Directory.Table) : (rows b t).length = t.size := by
  induction t with
  | empty => rfl
  | node e l r ih jh => simp [rows,Directory.Table.size,ih,jh]

theorem rows_at (b : ℕ) (xs : List Row) (p q : Path) (h : ℕ) (len : q.length ≤ h) :
    (rows b (Directory.table xs p h))[skip h q]? =
      some (pair b ((Directory.table xs p h).lookup q)) := by
  induction h generalizing p q with
  | zero =>
    have : q = [] := by simpa using len
    rw [this]; rfl
  | succ h ih =>
    cases q with
    | nil => rfl
    | cons x q =>
      have hh : q.length ≤ h := Nat.le_of_succ_le_succ len
      have left := Directory.table_size xs (p++[false]) h
      rw [← rows_size b] at left
      have valid := List.getElem?_eq_some_iff.mp (ih (p++[false]) q hh)
      cases x
      · simp only [Directory.table,rows,skip,Bool.false_eq_true,↓reduceIte,Nat.one_add,
          List.getElem?_cons_succ,Directory.Table.lookup]
        rw [List.getElem?_append_left valid.choose,ih _ _ hh]
      · simp only [Directory.table,rows,skip,↓reduceIte,Directory.Table.lookup]
        rw [←left,show (rows b (Directory.table xs (p++[false]) h)).length + 1 + skip h q =
          ((rows b (Directory.table xs (p++[false]) h)).length + skip h q)+1 by omega,
          List.getElem?_cons_succ,List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left,ih _ _ hh]

end FormalResearch.Discrete.Offset.Search.Words
