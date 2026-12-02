module
public import Shifted.LVP.Linear
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Shifted.LVP

def nonzeroSign (a : Lin) := strictlyPos a || strictlyNeg a

theorem sign_dot {r : Lin} (h : nonzeroSign r=true) {x : Coords} (hx : ∀ i,0<x i) :
    dot r x≠0 := by
  simp only [nonzeroSign,Bool.or_eq_true] at h
  rcases h with hp|hn
  · exact (strictlyPos_dot hp hx).ne'
  · exact (strictlyNeg_dot hn hx).ne

def quadSign (q : Quad) (A : Rows) (positive : Bool) : Bool :=
  if positive then
    decide ((∀ i j : I,0≤symmetric q A i j) ∧ ∃ i j : I,0<symmetric q A i j)
  else
    decide ((∀ i j : I,symmetric q A i j≤0) ∧ ∃ i j : I,symmetric q A i j<0)

theorem quadSign_sound {q : Quad} {A : Rows} {s : Bool} (ok : quadSign q A s=true)
    (x : Coords) (hx : ∀ i,0<x i) : quadVal q (matVal A x)≠0 := by
  intro h
  have hz := symmetric_eval q A x
  rw [h,mul_zero] at hz
  cases s with
  | true =>
    obtain ⟨ha,i,j,hp⟩ := of_decide_eq_true ok
    have terms (a b : I) : 0≤(symmetric q A a b:ℚ)*x a*x b :=
      mul_nonneg (mul_nonneg (by exact_mod_cast ha a b) (hx a).le) (hx b).le
    have sum := Finset.sum_pos' (s := Finset.univ) (fun a _ => Finset.sum_nonneg (fun b _ => terms a b))
      ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun b _ => terms i b)
        ⟨j,Finset.mem_univ _,mul_pos (mul_pos (by exact_mod_cast hp) (hx i)) (hx j)⟩⟩
    exact sum.ne hz.symm
  | false =>
    obtain ⟨ha,i,j,hn⟩ := of_decide_eq_true ok
    have terms (a b : I) : (symmetric q A a b:ℚ)*x a*x b≤0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha a b) (hx a).le) (hx b).le
    have sum := Finset.sum_neg' (s := Finset.univ) (fun a _ => Finset.sum_nonpos (fun b _ => terms a b))
      ⟨i,Finset.mem_univ _,Finset.sum_neg' (fun b _ => terms i b)
        ⟨j,Finset.mem_univ _,mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by exact_mod_cast hn) (hx i)) (hx j)⟩⟩
    exact sum.ne hz

inductive Exclusion where
  | linear (i : ℕ)
  | quadratic (i : ℕ) (pos : Bool)
  | partners (i : ℕ)
  deriving Repr

def excludes (C : Conditions) (A : Rows) : Exclusion → Bool
  | .linear i => C.positive[i]?.any fun r => allNonpos (combination r A)
  | .quadratic i s => C.quadrics[i]?.any fun q => quadSign q A s
  | .partners i => C.partners[i]?.any fun P => P.all fun r => nonzeroSign (combination r A)

theorem exclusion_sound {C : Conditions} {A : Rows} (e : Exclusion) (he : excludes C A e=true) :
    Impossible C A := by
  intro x hx hm
  cases e with
  | linear i =>
    obtain ⟨r,hr,ok⟩ := (Option.any_eq_true _ _).mp he
    have hp := hm.1 r (List.mem_of_getElem? hr)
    rw [← combination_dot] at hp
    exact (allNonpos_dot ok hx).not_gt hp
  | quadratic i s =>
    obtain ⟨q,hq,ok⟩ := (Option.any_eq_true _ _).mp he
    exact quadSign_sound ok x hx (hm.2.1 q (List.mem_of_getElem? hq))
  | partners i =>
    obtain ⟨P,hP,ok⟩ := (Option.any_eq_true _ _).mp he
    obtain ⟨r,hr,h⟩ := hm.2.2 P (List.mem_of_getElem? hP)
    rw [← combination_dot] at h
    exact sign_dot (List.all_eq_true.mp ok r hr) hx h

/-- Eliminate one term from every row using a known zero linear form.
The same positive variables can be retained across all descendants. -/
def eliminated (A : Rows) (r : Lin) (j : I) : Rows :=
  let t := entry r j
  let sign : ℤ := if t<0 then -1 else 1
  List.ofFn fun i : I => List.ofFn fun u : I =>
    sign*(t*entry (atRow A i) u-entry (atRow A i) j*entry r u)

theorem eliminated_model {C : Conditions} {A : Rows} {r : Lin} {x : Coords} {j : I}
    (hj : entry r j≠0) (hz : dot r x=0) (h : Model C (matVal A x)) :
    Model C (matVal (eliminated A r j) x) := by
  let t := entry r j
  let σ : ℤ := if t<0 then -1 else 1
  have hp : 0<((σ:ℚ)*(t:ℚ)) := by
    by_cases neg : t<0
    · have hn : (t:ℚ)<0 := by exact_mod_cast neg
      simp [σ,neg,hn]
    · have hn : (0:ℚ)<t := by exact_mod_cast lt_of_le_of_ne (le_of_not_gt neg) (Ne.symm hj)
      simp [σ,neg,hn]
  have eq : matVal (eliminated A r j) x = fun i => ((σ:ℚ)*(t:ℚ))*matVal A x i := by
    funext i
    change dot (atRow (eliminated A r j) i) x=_
    calc
      _ = (σ:ℚ)*((t:ℚ)*dot (atRow A i) x-(entry (atRow A i) j:ℚ)*dot r x) := by
        simp only [eliminated,row_ofFn,dot,entry_ofFn,Int.cast_mul,Int.cast_sub,Finset.mul_sum,
          mul_sub,← Finset.sum_sub_distrib,σ,t]
        apply Finset.sum_congr rfl; intro u _; ring
      _ = _ := by rw [hz]; change _ = _*dot (atRow A i) x;ring
  rw [eq]; exact model_scale h hp

def proportional (A B : Rows) (s t : ℕ) : Bool :=
  decide (0<s ∧ 0<t ∧ ∀ i j : I,(s:ℤ)*entry (atRow A i) j=(t:ℤ)*entry (atRow B i) j)

theorem proportional_sound {A B : Rows} {s t : ℕ} {C : Conditions}
    (ok : proportional A B s t=true) (hB : Impossible C B) : Impossible C A := by
  obtain ⟨hs,ht,h⟩ := of_decide_eq_true ok
  intro x hx hm
  have hp : 0<(s:ℚ)/t := by positivity
  apply hB x hx
  have eq : matVal B x = fun i => ((s:ℚ)/t)*matVal A x i := by
    funext i
    have hn : (t:ℚ)≠0 := by positivity
    simp only [matVal,dot,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    have w : (s:ℚ)*(entry (atRow A i) j:ℚ)=(t:ℚ)*(entry (atRow B i) j:ℚ) := by exact_mod_cast h i j
    field_simp
    linear_combination -(x j)*w
  rw [eq]; exact model_scale hm hp

end Shifted.LVP
