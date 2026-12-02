module
public import Shifted.Four.Orbit
@[expose] public section
namespace Shifted.Four
noncomputable section
open scoped BigOperators

def Good (v : Fin 4 → ℕ) := ∀ s : Fin 4 → ℝ,∃ t : ℝ,∀ i,Safe (1/5) (s i+(v i:ℝ)*t)

/-- Transfer a uniform good point on a multi-parameter affine orbit to the
original line. Each auxiliary integer direction is within its stated width
from a real multiple of the original line. -/
theorem good_of_auxiliaries {n : ℕ} {v : Fin 4 → ℕ} {u : Fin n → Fin 4 → ℤ}
    {r : ℝ} (c width : Fin n → ℝ)
    (near : ∀ k i, |c k*(v i:ℝ)-(u k i:ℝ)| ≤ width k)
    (budget : (∑ k, (1/2:ℝ)*width k) ≤ r-1/5)
    (plane : ∀ s : Fin 4 → ℝ, ∃ (x : ℝ) (y : Fin n → ℝ), ∀ i,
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
  have abs_total : |∑ j, diff j|≤r-1/5 :=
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


end
end Shifted.Four
