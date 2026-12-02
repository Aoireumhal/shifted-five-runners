module
public import Shifted.Atlas
public meta import Shifted.Atlas
@[expose] public section
namespace Shifted.NativeAtlas.P47B013
def codes : List ℕ := [5677171201,5679268353,4861411841,5935153665,5668831745,5675123201,5949850113,5406704129,5675139585,5408801281,5677236737,5679333889,5947769345,5679383041,2430698113,2432795265,4580278913,5117149825,4582376065,5136024193,4582392449,5924569729,4586586753,5924586113,4867621505,3508650753,4045521665,4049715969,3779199745,3510780673,4047651585]
theorem checked : Atlas.verify 47 codes=true := by native_decide
theorem grid {code : ℕ} (h : code∈codes) : GridOn (Atlas.decode code) 47 (fun _ => True) :=
  Atlas.grid_of_verified (by decide) (by decide) checked h
end Shifted.NativeAtlas.P47B013
