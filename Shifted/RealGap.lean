module
public import Shifted.CertifiedHeight
@[expose] public section
namespace Shifted
noncomputable section
open scoped BigOperators

/-- Clearance for an arbitrary (possibly noncommensurable) real velocity vector. -/
def RealGoodAt (v : Fin 5 → ℝ) (r : ℝ) := ∀ s : Fin 5 → ℝ, ∃ t : ℝ, ∀ i, Safe r (s i+v i*t)

/-- Perturbing an already safe point costs at most the perturbation size. -/
theorem safe_perturbation {r e x z : ℝ} (safe : Safe r x) (bound : |z|≤e) : Safe (r-e) (x+z) := by
  obtain ⟨k,h1,h2⟩ := safe
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  exact ⟨k,by linarith,by linarith⟩

/-- A uniform positive surplus for high primitive integer directions. -/
theorem large_integer_surplus {v : Fin 5 → ℕ} (mono : StrictMono v) (pos : ∀i,0<v i)
    (prim : Primitive v) (large : 160000≤∑ i,v i) :
    RealGoodAt (fun i => (v i : ℝ)) (7/40) := by
  obtain ⟨_,mon,product,u,c,ind,near⟩ := Chart.minimum_geometry pos prim
  have small : Chart.minimum v 0≤1/20 := by
    by_contra! fail
    have lower (i : Fin 4) : (1/20:ℝ)<Chart.minimum v i := fail.trans_le (mon (Fin.zero_le i))
    have strict := Finset.prod_lt_prod_of_nonempty₀ (s:=Finset.univ) (f:=fun _ : Fin 4 => (1/20:ℝ))
      (g:=Chart.minimum v) (fun _ _ => by norm_num) (fun i _ => lower i) Finset.univ_nonempty
    have big : (160000:ℝ)≤∑ i,(v i:ℝ) := by exact_mod_cast large
    have upper := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<160000) big
    norm_num at strict
    linarith
  let e (j : Fin 1) : Fin 4 := j.castLE (by decide)
  have independent := ind.comp e (Fin.castLE_injective (by decide : 1≤4))
  intro s
  obtain ⟨x,y,plane⟩ := Chart.clearance_one Four.all_four_speeds LVP.Geo.five_vector_lonely mono pos independent s
  let k := ⌊y 0+1/2⌋
  let z := y 0-(k:ℝ)
  have k1 : (k:ℝ)≤y 0+1/2 := Int.floor_le _
  have k2 : y 0+1/2<(k:ℝ)+1 := Int.lt_floor_add_one _
  have hz : |z|≤1/2 := abs_le.mpr ⟨by dsimp [z];linarith,by dsimp [z];linarith⟩
  refine ⟨x+z*c 0,fun i => ?_⟩
  have good : Safe (1/5) (s i+(v i:ℝ)*x+y 0*(u 0 i:ℝ)) := by simpa [e] using plane i
  have shifted := safe_add_int good (-(k*u 0 i))
  have err : |z*(c 0*(v i:ℝ)-(u 0 i:ℝ))|≤1/40 := by
    rw [abs_mul]
    have h := mul_le_mul hz ((near 0 i).trans small) (abs_nonneg _) (by norm_num)
    linarith
  have safe := safe_perturbation shifted err
  convert safe using 1
  · norm_num
  · push_cast
    dsimp only [z]
    ring

end
end Shifted
