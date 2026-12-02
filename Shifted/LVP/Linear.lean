module
public import Shifted.LVP.Certificate
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace Shifted.LVP
abbrev I := Fin 10
abbrev Lin := List ℤ
abbrev Rows := List Lin
abbrev Coords := I → ℚ

def entry (a : Lin) (i : I) : ℤ := a[i.val]?.getD 0
def atRow (A : Rows) (i : I) : Lin := A[i.val]?.getD []
def dot (a : Lin) (x : Coords) : ℚ := ∑ i : I,(entry a i:ℚ)*x i
def matVal (A : Rows) (x : Coords) : Coords := fun i => dot (atRow A i) x

@[simp] theorem entry_ofFn (f : I → ℤ) (i : I) : entry (List.ofFn f) i=f i := by
  simp only [entry,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]
@[simp] theorem row_ofFn (f : I → Lin) (i : I) : atRow (List.ofFn f) i=f i := by
  simp only [atRow,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

def combination (w : Lin) (A : Rows) : Lin :=
  List.ofFn fun j : I => ∑ i : I, entry w i * entry (atRow A i) j

theorem combination_dot (w : Lin) (A : Rows) (x : Coords) :
    dot (combination w A) x=dot w (matVal A x) := by
  simp only [dot,combination,entry_ofFn,Int.cast_sum,Int.cast_mul,Finset.sum_mul,matVal,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

def allNonpos (v : Lin) : Bool := decide (∀ i : I,entry v i≤0)
def strictlyPos (v : Lin) : Bool := decide ((∀ i : I,0≤entry v i) ∧ ∃ i : I,0<entry v i)
def strictlyNeg (v : Lin) : Bool := decide ((∀ i : I,entry v i≤0) ∧ ∃ i : I,entry v i<0)

theorem allNonpos_dot {a : Lin} (h : allNonpos a=true) {x : Coords} (hx : ∀ i,0<x i) : dot a x≤0 := by
  apply Finset.sum_nonpos
  intro i _
  exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast of_decide_eq_true h i) (hx i).le

theorem strictlyPos_dot {a : Lin} (h : strictlyPos a=true) {x : Coords} (hx : ∀ i,0<x i) : 0<dot a x := by
  obtain ⟨h0,i,hi⟩ := of_decide_eq_true h
  apply Finset.sum_pos' (fun j _ => mul_nonneg (by exact_mod_cast h0 j) (hx j).le)
  exact ⟨i,Finset.mem_univ _,mul_pos (by exact_mod_cast hi) (hx i)⟩

theorem strictlyNeg_dot {a : Lin} (h : strictlyNeg a=true) {x : Coords} (hx : ∀ i,0<x i) : dot a x<0 := by
  obtain ⟨h0,i,hi⟩ := of_decide_eq_true h
  apply Finset.sum_neg' (fun j _ => mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h0 j) (hx j).le)
  exact ⟨i,Finset.mem_univ _,mul_neg_of_neg_of_pos (by exact_mod_cast hi) (hx i)⟩

/-- Each Plücker equation has the form x_a x_b − x_c x_d + x_e x_f. -/
structure Quad where
  a : I
  b : I
  c : I
  d : I
  e : I
  f : I
  deriving DecidableEq, Repr

def quadVal (q : Quad) (v : Coords) := v q.a*v q.b-v q.c*v q.d+v q.e*v q.f
def outer (A : Rows) (a b i j : I) := entry (atRow A a) i * entry (atRow A b) j

def asymmetric (q : Quad) (A : Rows) (i j : I) :=
  outer A q.a q.b i j - outer A q.c q.d i j + outer A q.e q.f i j
def symmetric (q : Quad) (A : Rows) (i j : I) := asymmetric q A i j+asymmetric q A j i

private theorem outer_eval (A : Rows) (x : Coords) (a b : I) :
    (∑ i : I,∑ j : I,(outer A a b i j:ℚ)*x i*x j) = matVal A x a * matVal A x b := by
  simp only [outer,Int.cast_mul,matVal,dot,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem asymmetric_eval (q : Quad) (A : Rows) (x : Coords) :
    (∑ i : I,∑ j : I,(asymmetric q A i j:ℚ)*x i*x j) = quadVal q (matVal A x) := by
  simp only [asymmetric,Int.cast_add,Int.cast_sub,add_mul,sub_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,outer_eval,quadVal]

theorem symmetric_eval (q : Quad) (A : Rows) (x : Coords) :
    (∑ i : I,∑ j : I,(symmetric q A i j:ℚ)*x i*x j) = 2*quadVal q (matVal A x) := by
  simp only [symmetric,Int.cast_add,add_mul,Finset.sum_add_distrib,asymmetric_eval]
  rw [Finset.sum_comm]
  simp_rw [show ∀ (i j : I),(asymmetric q A i j:ℚ)*x j*x i=(asymmetric q A i j:ℚ)*x i*x j by intro i j;ring]
  rw [asymmetric_eval]
  ring

structure Conditions where
  positive : List Lin
  quadrics : List Quad
  partners : List (List Lin)
  deriving DecidableEq, Repr

def Model (C : Conditions) (v : Coords) : Prop :=
  (∀ r∈C.positive,0<dot r v) ∧ (∀ q∈C.quadrics,quadVal q v=0) ∧
    ∀ P∈C.partners,∃ r∈P,dot r v=0

def Impossible (C : Conditions) (A : Rows) : Prop := ∀ x : Coords,(∀ i,0<x i) → ¬Model C (matVal A x)

theorem model_scale {C : Conditions} {v : Coords} (h : Model C v) {t : ℚ} (ht : 0<t) :
    Model C (fun i => t*v i) := by
  have hv (r : Lin) : dot r (fun i => t*v i)=t*dot r v := by
    unfold dot; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _;ring
  refine ⟨fun r hr => hv r ▸ mul_pos ht (h.1 r hr),?_,?_⟩
  · intro q hq
    have qh := h.2.1 q hq
    unfold quadVal at *
    linear_combination t^2*qh
  · intro P hP
    obtain ⟨r,hr,e⟩ := h.2.2 P hP
    exact ⟨r,hr,by rw [hv,e,mul_zero]⟩
end Shifted.LVP
