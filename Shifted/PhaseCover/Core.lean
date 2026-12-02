module
public import Mathlib.Algebra.BigOperators.Fin
public import Shifted
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace Shifted.PhaseCover
open scoped BigOperators
abbrev Row := List ℤ
abbrev Face (d : ℕ) := Fin (d+1) → ℝ

def atC (p : Row) {d : ℕ} (i : Fin (d+1)) : ℤ := p[i.val]?.getD 0

@[simp] theorem atC_ofFn {d : ℕ} (f : Fin (d+1) → ℤ) (i : Fin (d+1)) : atC (List.ofFn f) i=f i := by
  simp only [atC,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

def val {d : ℕ} (h : Row) (x : Face d) := ∑ i,(atC h i:ℝ)*x i

def basis {d : ℕ} (i j : Fin (d+1)) : ℤ := if i=j then 1 else 0

theorem basis_eval {d : ℕ} (k : Fin (d+1)) (x : Face d) :
    (∑ i : Fin (d+1),(basis i k:ℝ)*x i)=x k := by simp [basis,ite_mul]

def negR (a : Row) := a.map Neg.neg

theorem val_neg {d : ℕ} (a : Row) (x : Face d) : val (negR a) x= -val a x := by
  simp only [val,← Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro i _
  cases e : a[i.val]? <;> simp [negR,atC,e,List.getElem?_map]

def satisfies {d : ℕ} (H : List Row) (x : Face d) := ∀ h∈H,0≤val h x

def chosen (H : List Row) (i : ℕ) := H[i]?.getD []

theorem chosen_pos {d : ℕ} {H : List Row} {x : Face d} (h : satisfies H x) (i : ℕ) : 0≤val (chosen H i) x := by
  cases e : H[i]? with
  | none => simp [chosen,e,val,atC]
  | some w => simpa [chosen,e] using h w (List.mem_of_getElem? e)

structure Evidence where
  den : ℕ
  terms : List (ℕ × ℕ)
  constant : ℕ
  deriving Repr

def weight {d : ℕ} (H : List Row) (i : Fin (d+1)) (ts : List (ℕ × ℕ)) : ℤ :=
  (ts.map (fun t => (t.2:ℤ)*atC (chosen H t.1) i)).sum

def certifies {d : ℕ} (H : List Row) (e : Evidence) (g : Row) := decide (0<e.den ∧ ∀ i : Fin (d+1),
  (e.den:ℤ)*atC g i=weight H i e.terms+(e.constant:ℤ)*basis i 0)

private theorem weight_pos {d : ℕ} (H : List Row) (x : Face d) (h : satisfies H x) (ts : List (ℕ × ℕ)) :
    0≤∑ i : Fin (d+1),(weight H i ts:ℝ)*x i := by
  induction ts with
  | nil => simp [weight]
  | cons t ts ih =>
    simp only [weight,List.map_cons,List.sum_cons,Int.cast_add,add_mul,Finset.sum_add_distrib,Int.cast_mul,Int.cast_natCast]
    have eq : (∑ i : Fin (d+1),(t.2:ℝ)*(atC (chosen H t.1) i:ℝ)*x i)=t.2*val (chosen H t.1) x := by
      simp only [val,Finset.mul_sum,mul_assoc]
    rw [eq]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (chosen_pos h _)) ih

theorem cert_sound {d : ℕ} {H : List Row} {e : Evidence} {g : Row} (h : certifies (d:=d) H e g=true)
    {x : Face d} (hx : x 0=1) (inside : satisfies H x) : 0≤val g x := by
  obtain ⟨hp,he⟩ := of_decide_eq_true h
  have bound : (e.den:ℝ)*val g x=(∑ i : Fin (d+1),(weight H i e.terms:ℝ)*x i)+e.constant*x 0 := by
    rw [← basis_eval 0 x,Finset.mul_sum]
    unfold val;rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _
    have eq : (e.den:ℝ)*(atC g i:ℝ)=(weight H i e.terms:ℝ)+(e.constant:ℝ)*(basis i 0:ℝ) := by exact_mod_cast he i
    linear_combination x i*eq
  rw [hx,mul_one] at bound
  have p : (0:ℝ)<e.den := by exact_mod_cast hp
  exact nonneg_of_mul_nonneg_right (bound ▸ add_nonneg (weight_pos H x inside _) (Nat.cast_nonneg _)) p

def lower {d : ℕ} (i : Fin d) : Row := List.ofFn fun j : Fin (d+1) => basis j i.succ
def upper {d : ℕ} (i : Fin d) : Row := List.ofFn fun j : Fin (d+1) => basis j 0-basis j i.succ

def box (d : ℕ) := (List.ofFn fun j : Fin d => [lower j,upper j]).flatten

theorem box_inside {d : ℕ} (x : Face d) (hx : x 0=1) (lo : ∀ i,0≤x i) (hi : ∀ i,x i≤1) : satisfies (box d) x := by
  intro w hw
  obtain ⟨s,hs,hw⟩ := List.mem_flatten.mp hw
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
  rcases List.mem_cons.mp hw with rfl|hh
  · simpa only [val,lower,atC_ofFn,basis_eval] using lo i.succ
  · have eq := List.mem_singleton.mp hh
    subst w
    simpa only [val,upper,atC_ofFn,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,basis_eval,hx,sub_nonneg] using hi i.succ
end Shifted.PhaseCover
