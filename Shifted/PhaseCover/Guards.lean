module
public import Shifted.PhaseCover.Core
@[expose] public section
namespace Shifted.PhaseCover
open scoped BigOperators

def phase {d : ℕ} (x : Face d) (i : Fin (d+1)) : ℝ := if i=0 then 0 else x i

def unitPhase {d : ℕ} (i j : Fin (d+1)) : ℤ := if i=0 then 0 else basis j i

private theorem phase_eval {d : ℕ} (k : Fin (d+1)) (x : Face d) :
    (∑ j : Fin (d+1),(unitPhase k j:ℝ)*x j)=phase x k := by
  by_cases e : k=0 <;> simp [unitPhase,phase,e,basis_eval]

def guard {d : ℕ} (v : Fin (d+1) → ℕ) (n : Row) (i j : Fin (d+1)) : Row :=
  let q : ℤ := (d:ℤ)+2
  let c := (v i:ℤ)*(q*atC n j+q-1)-(v j:ℤ)*(q*atC n i+1)
  List.ofFn fun k : Fin (d+1) => c*basis k 0+(q*(v j:ℤ))*unitPhase i k-(q*(v i:ℤ))*unitPhase j k

private theorem scalar_sum {d : ℕ} (a : ℤ) (f : Fin (d+1) → ℤ) (x : Face d) :
    (∑ i : Fin (d+1),((a*f i:ℤ):ℝ)*x i)=(a:ℝ)*(∑ i : Fin (d+1),(f i:ℝ)*x i) := by
  simp only [Int.cast_mul,Finset.mul_sum,mul_assoc]

theorem guard_value {d : ℕ} (v : Fin (d+1) → ℕ) (n : Row) (i j : Fin (d+1)) (x : Face d) (hx : x 0=1) :
    val (guard v n i j) x=(v i:ℝ)*(((d:ℝ)+2)*(atC n j:ℝ)+(d+2)-1)-
      (v j:ℝ)*(((d:ℝ)+2)*(atC n i:ℝ)+1)+((d:ℝ)+2)*(v j:ℝ)*phase x i-((d:ℝ)+2)*(v i:ℝ)*phase x j := by
  have affine (a b c : ℤ) : val (List.ofFn fun k : Fin (d+1) => a*basis k 0+b*unitPhase i k-c*unitPhase j k) x =
      (a:ℝ)*x 0+(b:ℝ)*phase x i-(c:ℝ)*phase x j := by
    simp only [val,atC_ofFn,Int.cast_sub,Int.cast_add,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    rw [scalar_sum,scalar_sum,scalar_sum,basis_eval,phase_eval,phase_eval]
  unfold guard
  rw [affine,hx,mul_one];push_cast;ring

def reached {d : ℕ} (v : Fin (d+1) → ℕ) (x : Face d) := ∃ t : ℝ,∀ i,
  Safe (1/((d:ℝ)+2)) (phase x i+(v i:ℝ)*t)

theorem reachable_of_guards {d : ℕ} {v : Fin (d+1) → ℕ} (hv : ∀ i,0<v i) {x : Face d} (hx : x 0=1)
    {n : Row} (h : ∀ i j,0≤val (guard v n i j) x) : reached v x := by
  let q : ℝ := (d:ℝ)+2
  have qp : 0<q := by dsimp [q];positivity
  let low (i : Fin (d+1)) : ℝ := ((atC n i:ℝ)+1/q-phase x i)/(v i:ℝ)
  let high (i : Fin (d+1)) : ℝ := ((atC n i:ℝ)+1-1/q-phase x i)/(v i:ℝ)
  have bound (i j : Fin (d+1)) : low i≤high j := by
    have pi : (0:ℝ)<v i := by exact_mod_cast hv i
    have pj : (0:ℝ)<v j := by exact_mod_cast hv j
    have eq := h i j;rw [guard_value v n i j x hx] at eq
    change 0≤(v i:ℝ)*(q*(atC n j:ℝ)+q-1)-(v j:ℝ)*(q*(atC n i:ℝ)+1)+q*(v j:ℝ)*phase x i-q*(v i:ℝ)*phase x j at eq
    dsimp only [low,high]
    apply (div_le_div_iff₀ pi pj).mpr
    apply (mul_le_mul_iff_right₀ qp).mp
    field_simp
    linarith only [eq]
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ low Finset.univ_nonempty
  refine ⟨low i,fun j => ⟨atC n j,?_,?_⟩⟩
  · have pj : (0:ℝ)<v j := by exact_mod_cast hv j
    have lo := (div_le_iff₀ pj).mp (hi j (Finset.mem_univ _))
    change (atC n j:ℝ)+1/q≤_
    linarith only [lo]
  · have pj : (0:ℝ)<v j := by exact_mod_cast hv j
    have up := (le_div_iff₀ pj).mp (bound i j)
    change _≤(atC n j:ℝ)+1-1/q
    linarith only [up]

inductive Tree where
  | leaf (n : Row) (certs : List Evidence)
  | split (a : Row) (pos neg : Tree)
  deriving Repr

def validate {d : ℕ} (v : Fin (d+1) → ℕ) (H : List Row) : Tree → Bool
  | .leaf n certs => decide (∀ i j : Fin (d+1),certs[i.val*(d+1)+j.val]?.any (fun e => certifies (d:=d) H e (guard v n i j))=true)
  | .split a p m => validate v (H++[a]) p && validate v (H++[negR a]) m

private theorem extend {d : ℕ} {H : List Row} {x : Face d} (h : satisfies H x) {a : Row}
    (ha : 0≤val a x) : satisfies (H++[a]) x := by
  intro w hw
  rcases List.mem_append.mp hw with old|new
  · exact h w old
  · exact List.mem_singleton.mp new ▸ ha

theorem tree_sound {d : ℕ} {v : Fin (d+1) → ℕ} (hv : ∀ i,0<v i) {x : Face d} (hx : x 0=1)
    (t : Tree) (H : List Row) (h : satisfies H x) (ok : validate v H t=true) : reached v x := by
  induction t generalizing H with
  | leaf n es =>
    apply reachable_of_guards hv hx (n:=n)
    intro i j
    obtain ⟨e,_,he⟩ := (Option.any_eq_true _ _).mp (of_decide_eq_true ok i j)
    exact cert_sound he hx h
  | split a p m ip im =>
    simp only [validate,Bool.and_eq_true] at ok
    by_cases ap : 0≤val a x
    · exact ip _ (extend h ap) ok.1
    · exact im _ (extend h (by rw [val_neg];linarith)) ok.2

theorem all_phases {d : ℕ} {v : Fin (d+1) → ℕ} (hv : ∀ i,0<v i) (t : Tree) (ok : validate v (box d) t=true) :
    ∀ s : Fin (d+1) → ℝ,∃ T : ℝ,∀ i,Safe (1/((d:ℝ)+2)) (s i+(v i:ℝ)*T) := by
  intro s
  let τ := -s 0/(v 0:ℝ)
  let a (i : Fin (d+1)) := s i+(v i:ℝ)*τ
  let x (i : Fin (d+1)) : ℝ := if i=0 then 1 else a i-⌊a i⌋
  have hx : x 0=1 := by simp [x]
  have h0 : a 0=0 := by
    have p : (v 0:ℝ)≠0 := by exact_mod_cast (hv 0).ne'
    dsimp [a,τ];field_simp;ring
  have frac (i : Fin (d+1)) : phase x i=a i-⌊a i⌋ := by by_cases e : i=0 <;> simp [phase,x,e,h0]
  have lo (i) : 0≤x i := by
    by_cases e : i=0
    · simp [x,e]
    · simpa [x,e] using sub_nonneg.mpr (Int.floor_le (a i))
  have hi (i) : x i≤1 := by
    by_cases e : i=0
    · simp [x,e]
    · simp only [x,e,if_false];linarith only [Int.lt_floor_add_one (a i)]
  obtain ⟨s',hs⟩ := tree_sound hv hx t (box d) (box_inside x hx lo hi) ok
  refine ⟨τ+s',fun i => ?_⟩
  have w := safe_add_int (hs i) ⌊a i⌋
  rw [frac] at w
  have eq : a i-↑⌊a i⌋+(v i:ℝ)*s'+↑⌊a i⌋=s i+(v i:ℝ)*(τ+s') := by dsimp only [a];ring
  rwa [eq] at w
end Shifted.PhaseCover
