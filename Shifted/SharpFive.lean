module
public import Shifted.RealComplete
public import Shifted.PhaseCover.Sharp
public meta import Shifted.PhaseCover.Sharp
@[expose] public section
namespace Shifted
open PhaseCover

def canonicalSharpTree : Tree :=
  readTree 5 (include_str "PhaseCover/canonical-sharp.data")

theorem canonicalSharpChecked :
    Sharp.validate canonical (box 4) canonicalSharpTree = true := by native_decide

theorem canonicalSharp : RealGoodAt (fun i => (canonical i : ℝ)) (15/94) :=
  Sharp.all_phases (d:=4) (v:=canonical) (by decide) canonicalSharpTree canonicalSharpChecked

/-- The largest clearance guaranteed for every five strictly increasing
positive real speeds and all their initial phases. -/
theorem five_sharp_universal_clearance (r : ℝ) :
    (∀ v : Fin 5 → ℝ, StrictMono v → (∀ i, 0 < v i) → RealGoodAt v r) ↔ r ≤ 15/94 := by
  constructor
  · intro universal
    have mon : StrictMono canonical := by decide
    have pos : ∀ i, 0 < canonical i := by decide
    have good := universal (fun i => (canonical i : ℝ))
      (fun i j h => Nat.cast_lt.mpr (mon h)) (fun i => Nat.cast_pos.mpr (pos i))
    obtain ⟨t,safe⟩ := good Shifted.phase
    obtain ⟨i,k,close⟩ := canonical_upper t
    exact ((safe_iff _ _).mp (safe i) k).trans close
  · intro leq v mon pos
    have lower : RealGoodAt v (15/94) := by
      by_cases sixth : RealGoodAt v (1/6)
      · intro s
        obtain ⟨t,ht⟩ := sixth s
        refine ⟨t,fun i => ?_⟩
        obtain ⟨k,lo,hi⟩ := ht i
        exact ⟨k,by linarith,by linarith⟩
      · obtain ⟨d,dp,rfl⟩ := (five_all_positive_real_speeds mon pos).1 sixth
        exact (real_good_scale dp).2 canonicalSharp
    intro s
    obtain ⟨t,ht⟩ := lower s
    refine ⟨t,fun i => ?_⟩
    obtain ⟨k,lo,hi⟩ := ht i
    exact ⟨k,by linarith,by linarith⟩
end Shifted
