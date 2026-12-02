module
public import Shifted.OrbitStrategy
public import Shifted.BinaryKernel
@[expose] public section
namespace Shifted.Chart
open scoped BigOperators
noncomputable section

theorem two_auxiliary_clearance : TwoAuxiliaryClearance := two_auxiliary_of_plans Binary.exists_plan_kernel

theorem height_bound_of_four_lvp (four : FourSpeed) (lvp : FiveVectorLonely)
    {v : Fin 5 → ℕ} (mono : StrictMono v) (pos : ∀ i,0<v i) (prim : Primitive v)
    (bad : ¬Good v) : (∑ i,v i)<2700 := height_bound four lvp two_auxiliary_clearance mono pos prim bad

end
end Shifted.Chart
