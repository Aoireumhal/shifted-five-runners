module
public import Shifted.Orbit

@[expose] public section
namespace Shifted.Chart
noncomputable section
open Set Submodule Module MeasureTheory
open scoped BigOperators Pointwise

def form (h : Fin 5 → ℤ) (d : Fin 5 → ℝ) : ℝ := ∑ i, (h i:ℝ)*d i

/-- Every translate of a primitive rational hyperplane of ℓ¹-normal length
at least three attains the radius 1/3. The proof chooses a target in the
central cube, then cancels its integral scalar equation by a Bézout lift. -/
theorem target_in_hyperplane (h b : Fin 5 → ℤ) (bez : ∑ i, h i*b i = 1)
    (mass : (3:ℤ) ≤ ∑ i, |h i|) (s : Fin 5 → ℝ) :
    ∃ d : Fin 5 → ℝ, form h d=0 ∧ ∀ i, Safe (1/3) (s i+d i) := by
  let H : ℝ := ∑ i, |(h i:ℝ)|
  have hH : 3≤H := by dsimp [H];exact_mod_cast mass
  have hH0 : 0<H := by linarith
  let C := ∑ i, (h i:ℝ)*(1/2-s i)
  let m := ⌊C+1/2⌋
  have l : (m:ℝ)≤C+1/2 := Int.floor_le _
  have g : C+1/2<(m:ℝ)+1 := Int.lt_floor_add_one _
  let z := ((m:ℝ)-C)/H
  have hz : |z|≤1/6 := by
    rw [abs_le]
    constructor
    · apply (le_div_iff₀ hH0).mpr
      linarith
    · apply (div_le_iff₀ hH0).mpr
      linarith
  let eps (i : Fin 5) : ℝ := if h i<0 then -1 else 1
  have weight (i : Fin 5) : (h i:ℝ)*eps i=|(h i:ℝ)| := by
    by_cases neg : h i<0
    · have hr : (h i:ℝ)<0 := by exact_mod_cast neg
      simp [eps,neg,abs_of_neg hr]
    · have hr : 0≤(h i:ℝ) := by exact_mod_cast le_of_not_gt neg
      simp [eps,neg,abs_of_nonneg hr]
  have one (i : Fin 5) : |eps i|=1 := by by_cases low : h i<0 <;> simp [eps,low]
  let d (i : Fin 5) := (1/2-s i)+z*eps i-(m:ℝ)*(b i:ℝ)
  refine ⟨d,?_,fun i => ?_⟩
  · have term (i : Fin 5) : (h i:ℝ)*d i = (h i:ℝ)*(1/2-s i)+
        z*|(h i:ℝ)|-(m:ℝ)*((h i:ℝ)*(b i:ℝ)) := by
      rw [← weight i]
      dsimp [d];ring
    have b1 : (∑ i, (h i:ℝ)*(b i:ℝ))=1 := by exact_mod_cast bez
    simp only [form,term,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,b1,mul_one]
    change C+z*H-(m:ℝ)=0
    dsimp [z]
    field_simp [hH0.ne']
    ring
  · have small : |z*eps i|≤1/6 := by simpa [abs_mul,one] using hz
    obtain ⟨lo,hi⟩ := abs_le.mp small
    refine ⟨-(m*b i),?_,?_⟩ <;> dsimp [d] <;> push_cast <;> linarith

/-- Normalizing an integral nonzero functional simultaneously produces
a primitive normal vector and its coefficient Bézout witness. -/
theorem primitive_normal (a : Fin 5 → ℤ) (ne : a≠0) :
    ∃ (h b : Fin 5 → ℤ) (g : ℤ), g≠0 ∧ (∀ i, a i=g*h i) ∧ ∑ i, h i*b i=1 := by
  let g := Finset.univ.gcd a
  choose h hh using fun i : Fin 5 => Finset.gcd_dvd (f:=a) (Finset.mem_univ i)
  have hn : g≠0 := by
    intro zero
    apply ne
    funext i
    have eq := hh i
    change a i = g* h i at eq
    simpa [zero] using eq
  obtain ⟨b,bez⟩ := Finset.gcd_eq_sum_mul Finset.univ a
  refine ⟨h,b,g,hn,hh,?_⟩
  apply mul_left_cancel₀ hn
  calc
    g * ∑ i, h i * b i = ∑ i, (g*h i)*b i := by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
    _ = ∑ i, a i*b i := Finset.sum_congr rfl (fun i _ => by rw [hh i])
    _ = g := bez.symm
    _ = g*1 := by simp

/-- A nonzero integral relation among distinct positive speeds has ℓ¹ norm
at least three. A shorter relation could only identify two speeds. -/
theorem normal_mass {v : Fin 5 → ℕ} (mono : StrictMono v) (pos : ∀ i, 0<v i)
    {h : Fin 5 → ℤ} (ne : h≠0) (rel : ∑ i, h i*(v i:ℤ)=0) : (3:ℤ) ≤ ∑ i, |h i| := by
  classical
  by_contra! small
  obtain ⟨i,hi⟩ : ∃ i, h i≠0 := by
    by_contra! all
    exact ne (funext all)
  obtain ⟨j,ji,hj⟩ : ∃ j, j≠i ∧ h j≠0 := by
    by_contra! other
    have eq : (∑ k, h k*(v k:ℤ)) = h i*(v i:ℤ) := by
      apply Finset.sum_eq_single i
      · intro k _ ki
        simp [other k ki]
      · simp
    rw [eq] at rel
    exact (mul_ne_zero hi (by exact_mod_cast (pos i).ne')) rel
  have lowi : 1≤|h i| := by have := abs_pos.mpr hi;omega
  have lowj : 1≤|h j| := by have := abs_pos.mpr hj;omega
  have pair : |h i|+|h j| ≤ ∑ k, |h k| := by
    have bnd := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun k => |h k|)
      (Finset.subset_univ ({i,j} : Finset (Fin 5))) (fun k _ _ => abs_nonneg (h k))
    simpa [ji.symm] using bnd
  have zeros (k : Fin 5) (ki : k≠i) (kj : k≠j) : h k=0 := by
    by_contra nz
    have lowk : 1≤|h k| := by have := abs_pos.mpr nz;omega
    have bnd := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun k => |h k|)
      (Finset.subset_univ ({i,j,k} : Finset (Fin 5))) (fun k _ _ => abs_nonneg (h k))
    simp [ji.symm,ki.symm,kj.symm] at bnd
    omega
  have terms : (∑ k, h k*(v k:ℤ)) = h i*(v i:ℤ)+h j*(v j:ℤ) := by
    have eq := Finset.sum_subset (f:=fun k => h k*(v k:ℤ)) (Finset.subset_univ ({i,j}:Finset (Fin 5)))
      (fun k _ notMem => by
        have ki : k≠i := by intro e;subst k;exact notMem (by simp)
        have kj : k≠j := by intro e;subst k;exact notMem (by simp)
        simp [zeros k ki kj])
    simpa [ji.symm] using eq.symm
  rw [terms] at rel
  have lohi := abs_le.mp (show |h i|≤1 by omega)
  have lohj := abs_le.mp (show |h j|≤1 by omega)
  have signi : h i=1 ∨ h i= -1 := by omega
  have signj : h j=1 ∨ h j= -1 := by omega
  have p : (0:ℤ)<v i := by exact_mod_cast pos i
  have q : (0:ℤ)<v j := by exact_mod_cast pos j
  have diff : (v i:ℤ)≠(v j:ℤ) := by exact_mod_cast (fun e => ji (mono.injective e).symm : v i≠v j)
  rcases signi with one|one <;> rcases signj with two|two <;> rw [one,two] at rel <;> omega

end
end Shifted.Chart
