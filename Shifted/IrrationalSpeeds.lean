module
public import Shifted.RealDirections
@[expose] public section
namespace Shifted
noncomputable section
open scoped BigOperators

/-- A noncommensurable real vector normalized by its first speed has arbitrarily
    close integer multiples of large primitive height. -/
theorem high_integer_approximation {v : Fin 5 → ℝ} (mono : StrictMono v) (first : v 0=1)
    (no : ¬CommensurableSpeeds v) {η : ℝ} (eta : 0<η) :
    ∃ (q g : ℕ) (u : Fin 5 → ℕ), 0<q ∧ 0<g ∧ StrictMono u ∧ (∀i,0<u i) ∧ Primitive u ∧
      160000≤∑ i,u i ∧ ∀i, |(q:ℝ)*v i-(g:ℝ)*(u i:ℝ)|<η := by
  obtain ⟨δ,dp,apart⟩ := bounded_directions_separated no 160000
  obtain ⟨γ,γp,gaps⟩ := finite_positive_margin (fun j : Fin 4 => v j.succ-v j.castSucc)
    (fun j => sub_pos.mpr (Fin.strictMono_iff_lt_succ.mp mono j))
  let E := min η (min (1/2) (min δ (γ/3)))
  have epos : 0<E := by dsimp [E];positivity
  obtain ⟨n,np⟩ := exists_nat_one_div_lt epos
  obtain ⟨q,qp,w,close⟩ := simultaneous_integer_approximation v (m:=n+1) (by omega)
  have near (i) : |(q:ℝ)*v i-(w i:ℝ)|<E := (close i).trans (by simpa using np)
  have eta' : E≤η := min_le_left _ _
  have half : E≤1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have sep : E≤δ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have order : E≤γ/3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have qone : (1:ℝ)≤q := by exact_mod_cast qp
  have w0 : w 0=(q:ℤ) := by
    have h := abs_lt.mp ((near 0).trans_le half)
    rw [first,mul_one] at h
    have lo : -(1:ℤ)<(q:ℤ)-w 0 := by exact_mod_cast (show -(1:ℝ)<(q:ℝ)-(w 0:ℝ) by linarith)
    have hi : (q:ℤ)-w 0<1 := by exact_mod_cast (show (q:ℝ)-(w 0:ℝ)<1 by linarith)
    omega
  have wm : StrictMono w := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have growth : γ≤(q:ℝ)*(v j.succ-v j.castSucc) :=
      (gaps j).trans (le_mul_of_one_le_left (γp.le.trans (gaps j)) qone)
    have old := abs_lt.mp (near j.castSucc)
    have next := abs_lt.mp (near j.succ)
    have step : (w j.castSucc:ℝ)<(w j.succ:ℝ) := by nlinarith only [growth,order,γp,old.1,next.2]
    exact_mod_cast step
  have wp (i) : (0:ℤ)<w i :=
    (show (0:ℤ)<w 0 by rw [w0];exact_mod_cast qp).trans_le (wm.monotone (Fin.zero_le i))
  let a (i : Fin 5) := (w i).toNat
  have az (i) : (a i:ℤ)=w i := Int.toNat_of_nonneg (wp i).le
  have af (i) : (a i:ℝ)=(w i:ℝ) := by exact_mod_cast az i
  have am : StrictMono a := by
    intro i j ij
    have h := wm ij
    rw [←az i,←az j] at h
    exact_mod_cast h
  have ap (i) : 0<a i := by
    have h := wp i
    rw [←az i] at h
    exact_mod_cast h
  obtain ⟨g,u,gp,um,up,prim,recover⟩ := integer_primitive_factor a am ap
  have realRecover (i) : (g:ℝ)*(u i:ℝ)=(w i:ℝ) :=
    (show (g:ℝ)*(u i:ℝ)=(a i:ℝ) by exact_mod_cast recover i).trans (af i)
  have qeq : (g:ℝ)*(u 0:ℝ)=(q:ℝ) := (realRecover 0).trans (by exact_mod_cast w0)
  have big : 160000≤∑ i,u i := by
    by_contra! small
    have cap (i) : u i≤160000 :=
      (Finset.single_le_sum (f:=u) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans small.le
    obtain ⟨i,far⟩ := apart u cap (up 0)
    have eq : (q:ℝ)*v i-(w i:ℝ)=(g:ℝ)*((u 0:ℝ)*v i-(u i:ℝ)) := by
      rw [←qeq,←realRecover i]
      ring
    have near' := near i
    rw [eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg g)] at near'
    have gone : (1:ℝ)≤g := by exact_mod_cast gp
    have lower := le_mul_of_one_le_left (abs_nonneg ((u 0:ℝ)*v i-u i)) gone
    linarith only [near',lower,far,sep]
  exact ⟨q,g,u,qp,gp,um,up,prim,big,fun i => by rw [realRecover];exact (near i).trans_le eta'⟩

theorem normalized_noncommensurable_good {v : Fin 5 → ℝ} (mono : StrictMono v) (first : v 0=1)
    (no : ¬CommensurableSpeeds v) : RealGoodAt v (1/6) := by
  obtain ⟨q,g,u,_,gp,um,up,prim,large,near⟩ :=
    high_integer_approximation mono first no (show (0:ℝ)<1/120 by norm_num)
  have base := large_integer_surplus um up prim large
  have gr : (0:ℝ)<g := by exact_mod_cast gp
  have scaled := (real_good_scale (v:=fun i => (u i:ℝ)) gr).2 base
  have integer : RealGoodAt (fun i => ((g*u i:ℕ):ℝ)) (7/40) := by simpa using scaled
  intro s
  obtain ⟨t,lo,hi,hit⟩ := bounded_integer_time integer s
  refine ⟨(q:ℝ)*t,fun i => ?_⟩
  have err : |t*((q:ℝ)*v i-(g:ℝ)*(u i:ℝ))|≤1/120 := by
    rw [abs_mul,abs_of_nonneg lo]
    have h := mul_le_mul hi (near i).le (abs_nonneg _) (by norm_num)
    simpa using h
  have safe := safe_perturbation (hit i) err
  convert safe using 1
  · norm_num
  · push_cast
    ring

end
end Shifted
