module
public import Shifted.Four.Padding
public import Shifted.Four.Transfer
@[expose] public section
namespace Shifted.Four
noncomputable section
open scoped BigOperators

private theorem product_bound {a b c : ℝ} (hab : a≤b) (hbc : b≤c)
    (ha : 1/10<a) (hb : 4/15<a+b) (hc : 3/5<a+b+c) : 1/180<a*b*c := by
  have pa : 0<a := by linarith
  have pb := pa.trans_le hab
  have pc := pb.trans_le hbc
  have part (x y : ℝ) (px : 0<x) (py : 0<y) : (x-y)/x≤Real.log x-Real.log y := by
    have e := Real.log_le_sub_one_of_pos (div_pos py px)
    rw [Real.log_div py.ne' px.ne'] at e
    rw [show (x-y)/x=1-y/x by field_simp];linarith
  have h1 : 0≤(a-1/10)*(1/a-1/b) := mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr (one_div_le_one_div_of_le pa hab))
  have h2 : 0≤(a+b-4/15)*(1/b-1/c) := mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr (one_div_le_one_div_of_le pb hbc))
  have h3 : 0<(a+b+c-3/5)*(1/c) := mul_pos (sub_pos.mpr hc) (one_div_pos.mpr pc)
  have split : 0<(a-1/10)/a+(b-1/6)/b+(c-1/3)/c := by
    calc
      0 < (a-1/10)*(1/a-1/b)+(a+b-4/15)*(1/b-1/c)+(a+b+c-3/5)*(1/c) := by linarith
      _ = _ := by ring
  have logs : Real.log (1/10)+Real.log (1/6)+Real.log (1/3)<Real.log a+Real.log b+Real.log c := by
    linarith [part a (1/10) pa (by norm_num),part b (1/6) pb (by norm_num),part c (1/3) pc (by norm_num)]
  apply (Real.log_lt_log_iff (by norm_num) (by positivity)).mp
  rw [show (1/180:ℝ)=(1/10)*(1/6)*(1/3) by norm_num]
  simpa only [Real.log_mul (by positivity : (1/10:ℝ)*(1/6)≠0) (by norm_num : (1/3:ℝ)≠0),
    Real.log_mul (by norm_num : (1/10:ℝ)≠0) (by norm_num : (1/6:ℝ)≠0),
    Real.log_mul (by positivity : a*b≠0) pc.ne',Real.log_mul pa.ne' pb.ne'] using logs

theorem height_bound (two : Chart.TwoAuxiliaryClearance) {v : Fin 4 → ℕ} (mono : StrictMono v)
    (pos : ∀ i,0<v i) (prim : Primitive v) (bad : ¬Good v) : (∑ i,v i)<180 := by
  obtain ⟨_,mon,prod,u,c,ind,near⟩ := minimum_geometry pos prim
  have partialS {n : ℕ} (hn : n≤3) (r : ℝ)
      (orb : ∀ U : Fin n → Fin 4 → ℤ,LinearIndependent ℝ (fun j => shadow v (U j)) → Clearance v U r) :
      r-1/5 < ∑ j : Fin n,(1/2:ℝ)*minimum v (j.castLE hn) := by
    apply lt_of_not_ge;intro h
    exact bad (good_of_auxiliaries (u:=fun j => u (j.castLE hn)) (fun j => c (j.castLE hn)) _
      (fun j => near (j.castLE hn)) h (orb _ (ind.comp _ (Fin.castLE_injective hn))))
  have h1 := partialS (n:=1) (by decide) (1/4) (fun _ h => clearance_plane two mono pos h)
  have h2 := partialS (n:=2) (by decide) (1/3) (fun _ h => clearance_space mono pos h)
  have h3 := partialS (n:=3) (by decide) (1/2) (fun _ h => clearance_full (pos _) h)
  simp [Fin.sum_univ_succ] at h1 h2 h3
  have hprod := product_bound (mon (by decide : (0:Fin 3)≤1)) (mon (by decide : (1:Fin 3)≤2))
    (by linarith only [h1]) (by linarith only [h2]) (by linarith only [h3])
  simp [Fin.prod_univ_succ,mul_assoc] at prod
  have hpos : (0:ℝ)<∑ i,(v i:ℝ) := Finset.sum_pos (fun i _ => by exact_mod_cast pos i) Finset.univ_nonempty
  rw [mul_assoc] at hprod
  have hp : 1/(180:ℝ)<1/(∑ i,(v i:ℝ)) := hprod.trans_le (by simpa only [one_div] using prod)
  have bound := (div_lt_div_iff₀ (by norm_num : (0:ℝ)<180) hpos).mp hp
  exact_mod_cast (by linarith only [bound] : (∑ i,(v i:ℝ))<180)
end
end Shifted.Four
