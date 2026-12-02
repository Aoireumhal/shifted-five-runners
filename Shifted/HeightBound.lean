module
public import Shifted.Flags

@[expose] public section
namespace Shifted.Chart
noncomputable section
open scoped BigOperators

/-- The planar quotient case of the published two-dimensional cosimple
zonotope theorem. Two integral auxiliary rows give a rank-three orbit. -/
def TwoAuxiliaryClearance : Prop := ∀ (v : Fin 5 → ℕ) (u : Fin 2 → Fin 5 → ℤ),
  StrictMono v → (∀ i, 0<v i) → LinearIndependent ℝ (fun j => shadow v (u j)) →
  Clearance v u (1/4)

theorem height_bound (four : FourSpeed) (lvp : FiveVectorLonely) (two : TwoAuxiliaryClearance)
    {v : Fin 5 → ℕ} (mono : StrictMono v) (pos : ∀ i, 0<v i) (prim : Primitive v)
    (bad : ¬Good v) : (∑ i,v i)<2700 := by
  obtain ⟨_,mon,prod,u,c,ind,hnear⟩ := minimum_geometry pos prim
  have witness {n : ℕ} (hn : n≤4) (r : ℝ)
      (orb : ∀ U : Fin n → Fin 5 → ℤ, LinearIndependent ℝ (fun j => shadow v (U j)) →
        Clearance v U r) : AuxiliaryWitness v (fun j => minimum v (j.castLE hn)) r := by
    let e (i : Fin n) := i.castLE hn
    refine ⟨fun j => u (e j),fun j => c (e j),fun j i => hnear (e j) i,?_⟩
    apply orb
    exact ind.comp e (Fin.castLE_injective hn)
  apply height_from_four_witnesses pos bad (mon (show (0:Fin 4)≤1 by decide))
    (mon (show (1:Fin 4)≤2 by decide)) (mon (show (2:Fin 4)≤3 by decide))
  · convert witness (n:=1) (by decide) (1/5) (fun _ hi => clearance_one four lvp mono pos hi) using 2
    rename_i i;fin_cases i;rfl
  · convert witness (n:=2) (by decide) (1/4) (fun U hi => two v U mono pos hi) using 2
    rename_i i;fin_cases i <;> rfl
  · convert witness (n:=3) (by decide) (1/3) (fun _ hi => clearance_three mono pos hi) using 2
    rename_i i;fin_cases i <;> rfl
  · convert witness (n:=4) (by decide) (1/2) (fun _ hi => clearance_four (pos (Fin.last 4)) hi) using 2
    rename_i i;fin_cases i <;> rfl
  · simpa [Fin.prod_univ_succ,mul_assoc] using prod

end
end Shifted.Chart
