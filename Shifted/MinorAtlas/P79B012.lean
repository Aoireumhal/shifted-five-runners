module
public import Shifted.ActiveChecks
public meta import Shifted.ActiveChecks
@[expose] public section
namespace Shifted.MinorAtlas.P79B012
def codes : List ℕ := [5637424897,7248037633,6711248641,7784990465,6711281537,8321976193,6174329089,6442764545,9932425473,6442830081,9932491009,8321992961]
theorem checked : ActiveAtlas.verify 79 codes=true := by native_decide
theorem grid {c : ℕ} (h : c∈codes) : AtlasIndex.Property 79 c :=
  ActiveAtlas.grid_of_verified (by decide) (by decide) checked h
end Shifted.MinorAtlas.P79B012
