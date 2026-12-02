module
public import Shifted.Coverage

@[expose] public section
namespace Shifted
noncomputable section

/-- The exact integer data recorded by the auxiliary-plane search.
The function fields have a fixed, finite, executable domain. -/
structure NearCertificate where
  v : Fin 5 → ℕ
  num : ℕ
  den : ℕ
  u : Fin 5 → ℤ
  a : ℤ
  b : ℤ
  removed : Fin 5

def NearCertificate.projected (c : NearCertificate) (i : Fin 5) : ℤ :=
  c.a*(c.v i:ℤ)+c.b*c.u i

/-- Direct checks use only binary integer arithmetic and bounded indices. -/
def NearCertificate.Accepts (c : NearCertificate) : Prop :=
  0<c.den ∧
  (∀ i, 15*|(c.num:ℤ)*(c.v i:ℤ)-(c.den:ℤ)*c.u i|≤(c.den:ℤ)) ∧
  (∀ j : Fin 4, c.projected (c.removed.succAbove j)≠0) ∧
  (∀ j k : Fin 4, (c.projected (c.removed.succAbove j)).natAbs =
      (c.projected (c.removed.succAbove k)).natAbs → j=k) ∧
  (c.projected c.removed=0 ∨ ∃ j : Fin 4, c.projected c.removed=c.projected (c.removed.succAbove j)
    ∨ c.projected c.removed= -c.projected (c.removed.succAbove j))

instance (c : NearCertificate) : Decidable c.Accepts := by
  unfold NearCertificate.Accepts
  infer_instance

theorem NearCertificate.sound (four : FourSpeed) (c : NearCertificate)
    (ok : c.Accepts) (mono : StrictMono c.v) (pos : ∀ i, 0<c.v i) : Good c.v := by
  obtain ⟨den,near,hn,injection,collision⟩ := ok
  have cert : Compressible c.v c.u := ⟨c.removed,c.a,c.b,hn,injection,collision⟩
  apply good_of_close_plane (plane_good_of_compression four mono pos cert) ((c.num:ℝ)/c.den)
  intro i
  have hp : (0:ℝ)<c.den := by exact_mod_cast den
  have h : 15*|(c.num:ℝ)*(c.v i:ℝ)-(c.den:ℝ)*(c.u i:ℝ)|≤(c.den:ℝ) := by
    exact_mod_cast near i
  rw [show (c.num:ℝ)/c.den*(c.v i:ℝ)-(c.u i:ℝ)=
      ((c.num:ℝ)*(c.v i:ℝ)-(c.den:ℝ)*(c.u i:ℝ))/c.den by field_simp]
  rw [abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).2
  linarith

/-- A constructor with constant-size arithmetic reduction for the large table. -/
def fiveTuple {α : Type} (a b c d e : α) (i : Fin 5) : α :=
  match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e

end
end Shifted
