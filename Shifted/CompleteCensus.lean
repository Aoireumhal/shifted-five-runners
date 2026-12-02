module
public import Shifted.CensusVerified
public import Shifted.FiniteConnection
public import Shifted.PrimeCheck.P89
public import Shifted.PrimeCheck.P83
public import Shifted.PrimeCheck.P79
public import Shifted.PrimeCheck.P71
public import Shifted.PrimeCheck.P73
public import Shifted.PrimeCheck.P67
public import Shifted.PrimeCheck.P59
public import Shifted.PrimeCheck.P61
public import Shifted.PrimeCheck.P53
public import Shifted.PrimeCheck.P47
@[expose] public section
namespace Shifted.Scan.Instance
open scoped BigOperators

theorem all_frames (four : FourSpeed) : ∀ f∈frames, FrameSound f := by
  intro f mem
  simp only [frames,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact frame_sound four (by decide) (by decide) _ _ _ PrimeCheck.P89.verified Prefixes.P89.valid
  · exact frame_sound four (by decide) (by decide) _ _ _ PrimeCheck.P83.verified Prefixes.P83.valid
  · exact frame_sound four (by decide) (by decide) _ _ _ PrimeCheck.P79.verified Prefixes.P79.valid
  · exact frame_sound four (by decide) (by decide) _ _ _ PrimeCheck.P71.verified Prefixes.P71.valid
  · exact frame_sound four (by decide) (by decide) _ _ _ PrimeCheck.P73.verified Prefixes.P73.valid
  · exact frame_sound four (by decide) (by decide) _ _ _ PrimeCheck.P67.verified Prefixes.P67.valid
  · exact frame_sound four (by decide) (by decide) _ _ _ PrimeCheck.P59.verified Prefixes.P59.valid
  · exact frame_sound four (by decide) (by decide) _ _ _ PrimeCheck.P61.verified Prefixes.P61.valid
  · exact frame_sound four (by decide) (by decide) _ _ _ PrimeCheck.P53.verified Prefixes.P53.valid
  · exact frame_sound four (by decide) (by decide) _ _ _ PrimeCheck.P47.verified Prefixes.P47.valid

theorem bounded_exception (four : FourSpeed) {v : Fin 5 → ℕ} (mono : StrictMono v) (pos : ∀i,0<v i)
    (prim : Primitive v) (bad : ¬Good v) (height : (∑ i,v i)<2700) : v=canonical := by
  exact bounded_from_scan four frames (all_frames four) checked mono pos prim bad height

end Shifted.Scan.Instance
