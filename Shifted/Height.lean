module
public import Shifted.Coverage
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace Shifted
noncomputable section
open scoped BigOperators

/-- Transfer a uniform good point on a multi-parameter affine orbit to the
original line. Each auxiliary integer direction is within its stated width
from a real multiple of the original line. -/
theorem good_of_auxiliaries {n : ℕ} {v : Fin 5 → ℕ} {u : Fin n → Fin 5 → ℤ}
    {r : ℝ} (c width : Fin n → ℝ)
    (near : ∀ k i, |c k*(v i:ℝ)-(u k i:ℝ)| ≤ width k)
    (budget : (∑ k, (1/2:ℝ)*width k) ≤ r-1/6)
    (plane : ∀ s : Fin 5 → ℝ, ∃ (x : ℝ) (y : Fin n → ℝ), ∀ i,
      Safe r (s i+(v i:ℝ)*x+∑ k, y k*(u k i:ℝ))) : Good v := by
  intro s
  obtain ⟨x,y,h⟩ := plane s
  let k (j : Fin n) := ⌊y j+1/2⌋
  let z (j : Fin n) := y j-(k j:ℝ)
  have hz (j : Fin n) : |z j|≤1/2 := by
    have lo : (k j:ℝ)≤y j+1/2 := Int.floor_le _
    have up : y j+1/2<(k j:ℝ)+1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by dsimp [z]; linarith,by dsimp [z]; linarith⟩
  refine ⟨x+∑ j, z j*c j,fun i => ?_⟩
  let diff (j : Fin n) := z j*(c j*(v i:ℝ)-(u j i:ℝ))
  have sliced (j : Fin n) : |diff j|≤(1/2:ℝ)*width j := by
    dsimp [diff]
    rw [abs_mul]
    exact mul_le_mul (hz j) (near j i) (abs_nonneg _) (by norm_num)
  have abs_total : |∑ j, diff j|≤r-1/6 :=
    (Finset.abs_sum_le_sum_abs diff Finset.univ).trans
      ((Finset.sum_le_sum (fun j _ => sliced j)).trans budget)
  have lowhigh := abs_le.mp abs_total
  have safe := safe_add_int (h i) (-(∑ j, k j*u j i))
  obtain ⟨a,lo,hi⟩ := safe
  push_cast at lo hi
  have algebra (j : Fin n) : (v i:ℝ)*(z j*c j) =
      y j*(u j i:ℝ)-(k j:ℝ)*(u j i:ℝ)+diff j := by dsimp [diff,z]; ring
  have eq : (v i:ℝ)*(∑ j, z j*c j) =
      (∑ j, y j*(u j i:ℝ)) - (∑ j, (k j:ℝ)*(u j i:ℝ)) + ∑ j, diff j := by
    rw [Finset.mul_sum]
    simp_rw [algebra]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [mul_add,eq]
  exact ⟨a,by linarith [lowhigh.1],by linarith [lowhigh.2]⟩

/-- The exact product bound from the four strict partial sums. Applying
log u ≤ u-1 at u=bᵢ/λᵢ and summation by parts avoids numerical optimization. -/
theorem product_gt_one_over_2700 {a b c d : ℝ}
    (hab : a≤b) (hbc : b≤c) (hcd : c≤d) (ha : 1/15<a) (hb : 1/6<a+b)
    (hc : 1/3<a+b+c) (hd : 2/3<a+b+c+d) : 1/2700<a*b*c*d := by
  have pa : 0<a := by linarith
  have pb : 0<b := pa.trans_le hab
  have pc : 0<c := pb.trans_le hbc
  have pd : 0<d := pc.trans_le hcd
  have part (x y : ℝ) (px : 0<x) (py : 0<y) :
      (x-y)/x ≤ Real.log x-Real.log y := by
    have h := Real.log_le_sub_one_of_pos (div_pos py px)
    rw [Real.log_div py.ne' px.ne'] at h
    have eq : (x-y)/x=1-y/x := by field_simp
    linarith
  have s1 : 0≤(a-1/15)*(1/a-1/b) := mul_nonneg (sub_nonneg.mpr ha.le)
    (sub_nonneg.mpr (one_div_le_one_div_of_le pa hab))
  have s2 : 0≤(a+b-1/6)*(1/b-1/c) := mul_nonneg (sub_nonneg.mpr hb.le)
    (sub_nonneg.mpr (one_div_le_one_div_of_le pb hbc))
  have s3 : 0≤(a+b+c-1/3)*(1/c-1/d) := mul_nonneg (sub_nonneg.mpr hc.le)
    (sub_nonneg.mpr (one_div_le_one_div_of_le pc hcd))
  have s4 : 0<(a+b+c+d-2/3)*(1/d) := mul_pos (sub_pos.mpr hd) (one_div_pos.mpr pd)
  have split : 0<(a-1/15)/a+(b-1/10)/b+(c-1/6)/c+(d-1/3)/d := by
    calc
      0 < (a-1/15)*(1/a-1/b)+(a+b-1/6)*(1/b-1/c)+
        (a+b+c-1/3)*(1/c-1/d)+(a+b+c+d-2/3)*(1/d) := by linarith
      _ = _ := by ring
  have logs : Real.log (1/15)+Real.log (1/10)+Real.log (1/6)+Real.log (1/3) <
      Real.log a+Real.log b+Real.log c+Real.log d := by
    linarith [part a (1/15) pa (by norm_num),part b (1/10) pb (by norm_num),
      part c (1/6) pc (by norm_num),part d (1/3) pd (by norm_num)]
  apply (Real.log_lt_log_iff (by norm_num) (by positivity)).mp
  rw [show (1/2700:ℝ)=(1/15)*(1/10)*(1/6)*(1/3) by norm_num]
  have expansion (x y z t : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (ht : 0<t) :
      Real.log (x*y*z*t)=Real.log x+Real.log y+Real.log z+Real.log t := by
    rw [Real.log_mul (mul_pos (mul_pos hx hy) hz).ne' ht.ne',
      Real.log_mul (mul_pos hx hy).ne' hz.ne',Real.log_mul hx.ne' hy.ne']
  rw [expansion _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    expansion _ _ _ _ pa pb pc pd]
  exact logs

theorem sum_lt_2700_of_minima {N : ℕ} (hn : 0<N) {a b c d : ℝ}
    (hab : a≤b) (hbc : b≤c) (hcd : c≤d) (ha : 1/15<a) (hb : 1/6<a+b)
    (hc : 1/3<a+b+c) (hd : 2/3<a+b+c+d) (volume : a*b*c*d ≤ 1/(N:ℝ)) : N<2700 := by
  have h := (product_gt_one_over_2700 hab hbc hcd ha hb hc hd).trans_le volume
  have hp : (0:ℝ)<N := by exact_mod_cast hn
  have hN : (N:ℝ)<2700 := by
    apply (div_lt_div_iff₀ (by norm_num : (0:ℝ)<2700) hp).mp at h
    linarith
  exact_mod_cast hN

/-- An explicit family of integral lifts together with its uniform torus
clearance. These are the objects extracted from successive minima. -/
def AuxiliaryWitness {n : ℕ} (v : Fin 5 → ℕ) (width : Fin n → ℝ) (r : ℝ) : Prop :=
  ∃ (u : Fin n → Fin 5 → ℤ) (c : Fin n → ℝ),
    (∀ j i, |c j*(v i:ℝ)-(u j i:ℝ)|≤width j) ∧
    ∀ s : Fin 5 → ℝ, ∃ (x : ℝ) (y : Fin n → ℝ), ∀ i,
      Safe r (s i+(v i:ℝ)*x+∑ j, y j*(u j i:ℝ))

theorem auxiliaryWitness_forces_sum {n : ℕ} {v : Fin 5 → ℕ} {w : Fin n → ℝ}
    {r : ℝ} (bad : ¬Good v) (h : AuxiliaryWitness v w r) :
    r-1/6 < ∑ i, (1/2:ℝ)*w i := by
  obtain ⟨u,c,near,clearance⟩ := h
  exact lt_of_not_ge (fun sum => bad (good_of_auxiliaries (u:=u) c w near sum clearance))

/-- All rounding constants and the final integral height step in one theorem.
The remaining geometry supplies the four successive-minimum witnesses and the
specialized volume bound. -/
theorem height_from_four_witnesses {v : Fin 5 → ℕ} (pos : ∀ i, 0<v i)
    (bad : ¬Good v) {a b c d : ℝ} (hab : a≤b) (hbc : b≤c) (hcd : c≤d)
    (w1 : AuxiliaryWitness v ![a] (1/5)) (w2 : AuxiliaryWitness v ![a,b] (1/4))
    (w3 : AuxiliaryWitness v ![a,b,c] (1/3)) (w4 : AuxiliaryWitness v ![a,b,c,d] (1/2))
    (volume : a*b*c*d≤1/((∑ i,v i):ℕ)) : (∑ i,v i)<2700 := by
  have h1 := auxiliaryWitness_forces_sum bad w1
  have h2 := auxiliaryWitness_forces_sum bad w2
  have h3 := auxiliaryWitness_forces_sum bad w3
  have h4 := auxiliaryWitness_forces_sum bad w4
  simp [Fin.sum_univ_succ] at h1 h2 h3 h4
  exact sum_lt_2700_of_minima (Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty)
    hab hbc hcd (by linarith) (by linarith) (by linarith) (by linarith) volume

end
end Shifted
