module
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! A computable sparse polynomial identity checker for rational LVP certificates.
Exponents are triples of naturals. Polynomial coefficients are integers. -/
namespace Shifted.LVP
abbrev Mon := ℕ × ℕ × ℕ
abbrev Poly := List (Mon × ℤ)
abbrev Point := ℚ × ℚ × ℚ

def monVal (m : Mon) (x : Point) : ℚ := x.1^m.1 * x.2.1^m.2.1 * x.2.2^m.2.2

theorem mon_add (u v : Mon) (x : Point) : monVal (u+v) x=monVal u x*monVal v x := by
  simp [monVal,pow_add]; ring

def ev (p : Poly) (x : Point) : ℚ := (p.map (fun t => (t.2:ℚ)*monVal t.1 x)).sum

def coeff (p : Poly) (m : Mon) : ℤ := (p.map (fun t => if t.1=m then t.2 else 0)).sum

def mulP (p q : Poly) : Poly :=
  p.flatMap fun t => q.map fun u => (t.1+u.1,t.2*u.2)

def con (c : ℤ) : Poly := [((0,0,0),c)]

@[simp] theorem ev_nil (x : Point) : ev [] x=0 := rfl
@[simp] theorem ev_cons (t : Mon × ℤ) (p : Poly) (x : Point) :
    ev (t::p) x=(t.2:ℚ)*monVal t.1 x+ev p x := rfl
@[simp] theorem ev_append (p q : Poly) (x : Point) : ev (p++q) x = ev p x+ev q x := by
  simp [ev,List.sum_append]
@[simp] theorem ev_con (c : ℤ) (x : Point) : ev (con c) x = (c:ℚ) := by simp [con,monVal]

theorem ev_mul (p q : Poly) (x : Point) : ev (mulP p q) x=ev p x*ev q x := by
  have single (t : Mon × ℤ) : ∀ (a : Poly),
      ev (a.map fun u => (t.1+u.1,t.2*u.2)) x = ((t.2:ℚ)*monVal t.1 x)*ev a x := by
    intro a; induction a with
    | nil => simp
    | cons u a ih => simp only [List.map_cons,ev_cons,ih,Int.cast_mul,mon_add];ring
  induction p with
  | nil => simp [mulP]
  | cons t p ih =>
    simp only [mulP,List.flatMap_cons,ev_append,ev_cons,single] at ih ⊢
    rw [ih]; ring

def eqCoeff (p q : Poly) : Bool := (p++q).all (fun t => coeff p t.1 == coeff q t.1)

theorem ev_by_coeff (p : Poly) (s : Finset Mon) (x : Point)
    (h : ∀ t∈p,t.1∈s) : ev p x=∑ m∈s, (coeff p m:ℚ)*monVal m x := by
  induction p with
  | nil => simp [coeff]
  | cons t p ih =>
    have ht := h t List.mem_cons_self
    have hp (u) (hu : u∈p) := h u (List.mem_cons_of_mem _ hu)
    rw [ev_cons,ih hp]
    have coef (m : Mon) : (coeff (t::p) m : ℚ)=(if t.1=m then (t.2:ℚ) else 0)+(coeff p m:ℚ) := by
      by_cases e : t.1=m <;> simp [coeff,e]
    simp_rw [coef,add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem t.1 ht]
    · simp
    · intro m _ hm; simp [Ne.symm hm]

theorem eqCoeff_sound {p q : Poly} (h : eqCoeff p q=true) (x : Point) : ev p x=ev q x := by
  let s := ((p++q).map Prod.fst).toFinset
  have hmem (t : Mon × ℤ) (ht : t∈p++q) : t.1∈s := List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩)
  rw [ev_by_coeff p s x (fun t ht => hmem t (List.mem_append_left _ ht)),
      ev_by_coeff q s x (fun t ht => hmem t (List.mem_append_right _ ht))]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [beq_iff_eq.mp (List.all_eq_true.mp h t ht)]

end Shifted.LVP
