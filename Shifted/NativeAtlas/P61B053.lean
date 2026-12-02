module
public import Shifted.Atlas
public meta import Shifted.Atlas
@[expose] public section
namespace Shifted.NativeAtlas.P61B053
def codes : List ℕ := [5949883137,7560495873,7573078785,7556317953,7025771265,7562642177,7571030785,7025804033,7562674945,7571063553,7027917569,7812072321,7837270913,6761481089,7837451137,7562478593,7556318337,7562642561,7562675329,5666719105]
theorem checked : Atlas.verify 61 codes=true := by native_decide
theorem grid {code : ℕ} (h : code∈codes) : GridOn (Atlas.decode code) 61 (fun _ => True) :=
  Atlas.grid_of_verified (by decide) (by decide) checked h
end Shifted.NativeAtlas.P61B053
