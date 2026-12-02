module
public import Shifted.SharpFive
public import Shifted.CanonicalSharpKernel

public section
namespace Shifted

/-- The universal sharp bound with a kernel-checked standard-tuple certificate. -/
theorem five_sharp_universal_clearance_kernel_canonical (r : ℝ) :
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
        exact (real_good_scale dp).2 canonicalSharpKernel
    intro s
    obtain ⟨t,ht⟩ := lower s
    refine ⟨t,fun i => ?_⟩
    obtain ⟨k,lo,hi⟩ := ht i
    exact ⟨k,by linarith,by linarith⟩

#print axioms canonicalSharpKernel
#print axioms five_sharp_universal_clearance_kernel_canonical
end Shifted
