module
public import Shifted.CompleteCensus
public import Shifted.CertifiedHeight
public import Shifted.Dilation
@[expose] public section
namespace Shifted

/-- The unique primitive positively ordered five-moving-speed exception. -/
theorem five_unique_exception : UniqueException := by
  intro v mono pos prim
  constructor
  · intro bad
    exact Scan.Instance.bounded_exception Four.all_four_speeds mono pos prim bad (counterexample_height mono pos prim bad)
  · rintro rfl
    exact canonical_is_bad

/-- Without normalization, all positive ordered exceptions are positive integer
    dilations of the five consecutive speeds. -/
theorem five_all_ordered_speeds {v : Fin 5 → ℕ} (mono : StrictMono v) (pos : ∀i,0<v i) :
    ¬Good v ↔ ∃ d : ℕ, 0<d ∧ v=fun i => d*canonical i :=
  dilation_classification five_unique_exception mono pos

end Shifted
