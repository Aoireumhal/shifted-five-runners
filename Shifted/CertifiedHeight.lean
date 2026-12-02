module
public import Shifted.Four.Main
public import Shifted.LVP.Five
public import Shifted.TwoAuxiliary

@[expose] public section
namespace Shifted
open scoped BigOperators

/-- Every primitive, strictly ordered five-speed counterexample has speed sum at most 2699. -/
theorem counterexample_height {v : Fin 5 → ℕ} (mono : StrictMono v)
    (pos : ∀ i, 0 < v i) (prim : Primitive v) (bad : ¬ Good v) :
    (∑ i, v i) < 2700 :=
  Chart.height_bound_of_four_lvp Four.all_four_speeds LVP.Geo.five_vector_lonely mono pos prim bad

end Shifted
