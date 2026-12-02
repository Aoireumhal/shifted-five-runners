module
public import Shifted.LVP.Polynomial

@[expose] public section
namespace Shifted.LVP

structure System where
  pos : List Poly
  zeros : List Poly
  deriving DecidableEq, Repr

def Satisfies (s : System) (x : Point) :=
  (∀ p∈s.pos,0<ev p x) ∧ (∀ p∈s.zeros,ev p x=0)

abbrev PosTerms := List (ℕ × List ℕ)
abbrev IdealTerms := List (ℕ × Poly)

def positiveProduct (g : List Poly) : List ℕ → Poly
  | [] => con 1
  | i::is => mulP (g[i]?.getD (con 1)) (positiveProduct g is)

def positiveSum (g : List Poly) : PosTerms → Poly
  | [] => []
  | (c,is)::ts => mulP (con (c+1)) (positiveProduct g is) ++ positiveSum g ts

def idealSum (h : List Poly) : IdealTerms → Poly
  | [] => []
  | (i,c)::ts => mulP c (h[i]?.getD []) ++ idealSum h ts

theorem positive_product {g : List Poly} {x : Point} (hg : ∀ p∈g,0<ev p x) :
    ∀ is, 0<ev (positiveProduct g is) x
  | [] => by simp [positiveProduct]
  | i::is => by
    rw [positiveProduct,ev_mul]
    apply mul_pos _ (positive_product hg is)
    cases e : g[i]? with
    | none => simp
    | some p => exact hg p (List.mem_of_getElem? e)

theorem positive_sum {g : List Poly} {x : Point} (hg : ∀ p∈g,0<ev p x) :
    ∀ ts : PosTerms,ts≠[] → 0<ev (positiveSum g ts) x
  | [],h => False.elim (h rfl)
  | (c,is)::ts,_ => by
    rw [positiveSum,ev_append,ev_mul,ev_con]
    have h := mul_pos (by positivity : 0<(((c:ℤ)+1:ℤ):ℚ)) (positive_product hg is)
    cases ts with
    | nil => simpa [positiveSum] using h
    | cons t ts => exact add_pos h (positive_sum hg _ (List.cons_ne_nil _ _))

theorem ideal_zero {h : List Poly} {x : Point} (hh : ∀ p∈h,ev p x=0) :
    ∀ ts : IdealTerms, ev (idealSum h ts) x=0
  | [] => rfl
  | (i,c)::ts => by
    have hi : ev (h[i]?.getD []) x=0 := by
      cases e : h[i]? with
      | none => rfl
      | some p => exact hh p (List.mem_of_getElem? e)
    simp [idealSum,ev_mul,hi,ideal_zero hh ts]

/-- A signed polynomial identity, with a strictly positive combination on one
side, or a non-square obstruction times a strictly positive combination. -/
inductive Certificate where
  | positive (eqs : IdealTerms) (pos : PosTerms)
  | nonsquare (eqs : IdealTerms) (pos : PosTerms) (w : Poly) (d : ℕ)
  deriving Repr

def obstruction (w : Poly) (d : ℕ) : Poly := mulP w w ++ con (-(d:ℤ))

def check (s : System) : Certificate → Bool
  | .positive eqs ps => !ps.isEmpty && eqCoeff (idealSum s.zeros eqs) (positiveSum s.pos ps)
  | .nonsquare eqs ps w d => !ps.isEmpty && (d==3 || d==5 || d==12) &&
      eqCoeff (idealSum s.zeros eqs) (mulP (positiveSum s.pos ps) (obstruction w d))

theorem certificate_sound (s : System) (c : Certificate) (checked : check s c=true) :
    ∀ x, ¬ Satisfies s x := by
  intro x hs
  rcases c with ⟨es,ps⟩ | ⟨es,ps,w,d⟩
  · simp only [check,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at checked
    have he := eqCoeff_sound checked.2 x
    rw [ideal_zero hs.2] at he
    exact (positive_sum hs.1 ps checked.1).ne he
  · simp only [check,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
      Bool.or_eq_true,beq_iff_eq] at checked
    have hd : ¬ IsSquare (d:ℚ) := by
      rcases checked.1.2 with (rfl|rfl)|rfl <;> norm_num
    have he := eqCoeff_sound checked.2 x
    rw [ideal_zero hs.2,ev_mul] at he
    have ho := (mul_eq_zero.mp he.symm).resolve_left (positive_sum hs.1 ps checked.1.1).ne'
    simp [obstruction,ev_mul] at ho
    exact hd ⟨ev w x,by linarith⟩

theorem batch_sound (t : List (System × Certificate)) (ok : t.all (fun e => check e.1 e.2)=true) :
    ∀ e∈t,∀ x,¬ Satisfies e.1 x :=
  fun e h => certificate_sound _ _ (List.all_eq_true.mp ok e h)
end Shifted.LVP
