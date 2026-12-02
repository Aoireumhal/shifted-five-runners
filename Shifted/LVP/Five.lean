module
public import Shifted.LVP.MinorModel
public import Shifted.LVP.G11111.B030
public import Shifted.LVP.G2111.B006
public import Shifted.LVP.G221.B001
public import Shifted.LVP.G311.Kernel
public import Shifted.LVP.G32.B000
public import Shifted.LVP.G41.Kernel

@[expose] public section
namespace Shifted.LVP.Geo

theorem six_cases (s : Fin 6) : Impossible (caseC s) (caseA s) := by
  fin_cases s
  · exact G11111.root_excluded
  · exact G2111.root_excluded
  · exact G221.root_excluded
  · exact G311.root_kernel
  · exact G32.root_excluded
  · exact G41.root_kernel

theorem five_vector_lonely : FiveVectorLonely := by
  intro w d mono pos indep
  let u : J → ℤ := fun i => (w i:ℤ)
  have hu (i : J) : 0<u i := by dsimp [u];exact_mod_cast pos i
  have mono' : StrictMono u := by intro i j ij;dsimp [u];exact_mod_cast mono ij
  have diff : ¬ identicallyRanked (orderRank (slope u d)) := by
    intro all; obtain ⟨i,j,ne⟩ := indep
    have eq := slope_eq _ ((all i).trans (all j).symm)
    have pi : (u i:ℚ)≠0 := by exact_mod_cast (hu i).ne'
    have pj : (u j:ℚ)≠0 := by exact_mod_cast (hu j).ne'
    unfold slope at eq
    have bad := (div_eq_div_iff pi pj).mp eq
    apply ne
    have hz : u i*d j=u j*d i := by exact_mod_cast (by linarith only [bad] : (u i:ℚ)*d j=(u j:ℚ)*d i)
    exact hz
  obtain ⟨o,order,labels⟩ := order_exists _ diff
  obtain ⟨z,hz,image⟩ := root_param hu order
  by_contra fail
  apply six_cases o.shape z hz
  rw [image]
  refine ⟨model_positivity hu mono' order,?_,?_⟩
  · rw [case_quads];exact plucker_valid _ _
  · rw [case_partners];exact all_partners labels u d fail
end Shifted.LVP.Geo
