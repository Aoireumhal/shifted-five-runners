module
public import Shifted
public import Mathlib.Algebra.GCDMonoid.Finset
@[expose] public section
namespace Shifted
noncomputable section

/-- Scaling every speed by the same positive integer just rescales the time. -/
theorem good_dilate (v : Fin 5 → ℕ) {d : ℕ} (pos : 0<d) :
    Good (fun i => d*v i) ↔ Good v := by
  have nonzero : (d:ℝ)≠0 := by exact_mod_cast pos.ne'
  constructor
  · intro good s
    obtain ⟨t,ht⟩ := good s
    refine ⟨d*t,fun i => ?_⟩
    simpa [Nat.cast_mul,mul_assoc,mul_left_comm,mul_comm] using ht i
  · intro good s
    obtain ⟨t,ht⟩ := good s
    refine ⟨t/d,fun i => ?_⟩
    change Safe (1/6) (s i+((d*v i:ℕ):ℝ)*(t/d))
    rw [Nat.cast_mul,show (d:ℝ)*(v i:ℝ)*(t/d)=(v i:ℝ)*t by field_simp]
    exact ht i

/-- The same classification without the primitive normalization. -/
theorem dilation_classification (classification : UniqueException) {v : Fin 5 → ℕ}
    (mono : StrictMono v) (pos : ∀i,0<v i) :
    ¬Good v ↔ ∃ d : ℕ, 0<d ∧ v=fun i => d*canonical i := by
  constructor
  · intro bad
    let g := Finset.univ.gcd v
    have divides (i : Fin 5) : g∣v i := Finset.gcd_dvd (Finset.mem_univ i)
    have gp : 0<g := Nat.pos_of_dvd_of_pos (divides 0) (pos 0)
    let u (i : Fin 5) := v i/g
    have recover (i : Fin 5) : g*u i=v i := Nat.mul_div_cancel' (divides i)
    have restore : (fun i => g*u i)=v := funext recover
    have up (i) : 0<u i := by
      have h := pos i
      rw [←recover i] at h
      exact Nat.pos_of_mul_pos_left h
    have um : StrictMono u := by
      intro i j ij
      have h := mono ij
      rw [←recover i,←recover j] at h
      exact Nat.lt_of_mul_lt_mul_left h
    have prim : Primitive u := by
      intro d hd
      have h : g*d∣g := Finset.dvd_gcd (fun i _ => recover i ▸ Nat.mul_dvd_mul_left g (hd i))
      have h' : g*d∣g*1 := by simpa using h
      exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_left gp h')
    have fail : ¬Good u := fun ok => bad (restore ▸ (good_dilate u gp).2 ok)
    have key := (classification u um up prim).1 fail
    exact ⟨g,gp,by rw [←key];exact restore.symm⟩
  · rintro ⟨d,dp,rfl⟩ ok
    exact canonical_is_bad ((good_dilate canonical dp).1 ok)
end
end Shifted
