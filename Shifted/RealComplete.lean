module
public import Shifted.Complete
public import Shifted.IrrationalSpeeds
@[expose] public section
namespace Shifted
noncomputable section

theorem noncommensurable_good {v : Fin 5 → ℝ} (mono : StrictMono v) (pos : ∀i,0<v i)
    (no : ¬CommensurableSpeeds v) : RealGoodAt v (1/6) := by
  let w (i : Fin 5) := v i/v 0
  have p0 := pos 0
  have wm : StrictMono w := fun _ _ ij => div_lt_div_of_pos_right (mono ij) p0
  have w0 : w 0=1 := div_self p0.ne'
  have identity (i) : v 0*w i=v i := by dsimp [w];field_simp
  have wn : ¬CommensurableSpeeds w := by
    rintro ⟨c,cp,u,hu⟩
    apply no
    refine ⟨v 0*c,mul_pos p0 cp,u,fun i => ?_⟩
    rw [←identity i,hu]
    ring
  have hit := (real_good_scale p0).2 (normalized_noncommensurable_good wm w0 wn)
  exact (funext identity) ▸ hit

/-- Five strictly increasing positive real speeds fail the one-sixth
    clearance for some real phases exactly when they are proportional to 1,...,5. -/
theorem five_all_positive_real_speeds {v : Fin 5 → ℝ} (mono : StrictMono v) (pos : ∀i,0<v i) :
    ¬RealGoodAt v (1/6) ↔ ∃ d : ℝ, 0<d ∧ v=fun i => d*(canonical i:ℝ) := by
  constructor
  · intro fail
    by_cases h : CommensurableSpeeds v
    · obtain ⟨c,cp,u,eq⟩ := h
      have up (i) : 0<u i := by
        exact_mod_cast (pos_of_mul_pos_right (eq i ▸ pos i) cp.le : (0:ℝ)<u i)
      have um : StrictMono u := by
        intro i j ij
        have hi := mono ij
        rw [eq i,eq j] at hi
        exact_mod_cast (lt_of_mul_lt_mul_left hi cp.le)
      have bad : ¬Good u := by
        intro cu
        have scaled := (real_good_scale (v:=fun i => (u i:ℝ)) cp).2 cu
        exact fail ((funext eq).symm ▸ scaled)
      obtain ⟨d,dp,idu⟩ := (five_all_ordered_speeds um up).1 bad
      refine ⟨c*d,mul_pos cp (by exact_mod_cast dp),funext (fun i => ?_)⟩
      rw [eq i,idu]
      push_cast
      ring
    · exact (fail (noncommensurable_good mono pos h)).elim
  · rintro ⟨d,dp,rfl⟩ good
    exact canonical_is_bad ((real_good_scale (v:=fun i => (canonical i:ℝ)) dp).1 good)

end
end Shifted
