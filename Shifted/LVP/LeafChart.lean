module
public import Shifted.LVP.Steps

@[expose] public section

namespace Shifted.LVP

/-- Fraction-free terminal charts. The last active minor supplies a positive denominator. -/
structure LeafChart where
  u : I
  v : I
  w : I
  base : I
  deriving Repr, DecidableEq

def supported (c : LeafChart) (r : Lin) : Bool := decide (∀ i : I, entry r i =
    (if i=c.u then entry r c.u else 0) + (if i=c.v then entry r c.v else 0) +
    (if i=c.w then entry r c.w else 0) + (if i=c.base then entry r c.base else 0))

def projected (c : LeafChart) (r : Lin) : Poly :=
  [((1,0,0),entry r c.u),((0,1,0),entry r c.v),((0,0,1),entry r c.w),((0,0,0),entry r c.base)]

def pointAt (c : LeafChart) (x : Coords) : Point := (x c.u/x c.base,x c.v/x c.base,x c.w/x c.base)

private theorem delta_sum (j : I) (a : ℤ) (x : Coords) :
    (∑ i : I, ((if i=j then a else 0 : ℤ):ℚ)*x i)=(a:ℚ)*x j := by
  simp [ite_mul]

theorem projected_dot {c : LeafChart} {r : Lin} (h : supported c r=true)
    (x : Coords) (hx : 0<x c.base) :
    ev (projected c r) (pointAt c x)=dot r x/x c.base := by
  have form := of_decide_eq_true h
  have split : dot r x = (entry r c.u:ℚ)*x c.u+(entry r c.v:ℚ)*x c.v+
      (entry r c.w:ℚ)*x c.w+(entry r c.base:ℚ)*x c.base := by
    unfold dot
    conv_lhs => arg 2; ext i; rw [form i]
    simp only [Int.cast_add,add_mul,Finset.sum_add_distrib,delta_sum]
  rw [split]
  simp [projected,monVal,pointAt]
  field_simp <;> ring

def quadP (q : Quad) (A : Rows) (c : LeafChart) : Poly :=
  let p := fun i => projected c (atRow A i)
  mulP (p q.a) (p q.b) ++ mulP (con (-1)) (mulP (p q.c) (p q.d)) ++ mulP (p q.e) (p q.f)

theorem quadP_eval {A : Rows} {c : LeafChart} (h : ∀ i,supported c (atRow A i)=true)
    (q : Quad) (x : Coords) (hx : 0<x c.base) :
    ev (quadP q A c) (pointAt c x)=quadVal q (matVal A x)/(x c.base)^2 := by
  simp only [quadP,ev_append,ev_mul,ev_con,projected_dot (h _) x hx,quadVal,matVal,Int.cast_neg,Int.cast_one]
  ring

def aligned {α β : Type} (m : α → β → Bool) : List α → List β → Bool
  | [],[] => true
  | a::as',b::bs => m a b && aligned m as' bs
  | _,_ => false

theorem aligned_exists {α β : Type} {m : α → β → Bool} {s : List α} {t : List β}
    (h : aligned m s t=true) {b : β} (hb : b∈t) : ∃ a∈s,m a b=true := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [aligned]
  | cons a s ih =>
    cases t with
    | nil => simp at hb
    | cons d ds =>
      simp only [aligned,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb with rfl | member
      · exact ⟨a,List.mem_cons_self,h.1⟩
      · obtain ⟨z,hz,hm⟩ := ih h.2 member
        exact ⟨z,List.mem_cons_of_mem _ hz,hm⟩

def chartMatches (C : Conditions) (A : Rows) (c : LeafChart) (s : System) : Bool :=
  decide (∀ i : I,supported c (atRow A i)=true) &&
  aligned (fun r p => let a := combination r A; supported c a && eqCoeff (projected c a) p) C.positive s.pos &&
  aligned (fun q p => eqCoeff (quadP q A c) p) C.quadrics s.zeros

theorem chart_impossible {C : Conditions} {A : Rows} {c : LeafChart} {s : System}
    (ok : chartMatches C A c s=true) (excluded : ∀ y,¬ Satisfies s y) : Impossible C A := by
  intro x hx hm
  simp only [chartMatches,Bool.and_eq_true] at ok
  apply excluded (pointAt c x)
  constructor
  · intro p hp
    obtain ⟨r,hr,matchR⟩ := aligned_exists ok.1.2 hp
    simp only [Bool.and_eq_true] at matchR
    rw [← eqCoeff_sound matchR.2,projected_dot matchR.1 x (hx _),combination_dot]
    exact div_pos (hm.1 r hr) (hx _)
  · intro p hp
    obtain ⟨q,hq,matchQ⟩ := aligned_exists ok.2 hp
    rw [← eqCoeff_sound matchQ,quadP_eval (of_decide_eq_true ok.1.1) q x (hx _),hm.2.1 q hq,zero_div]

end Shifted.LVP
