module
public import Shifted.Plane

@[expose] public section
namespace Shifted
noncomputable section

def GridOn {ι : Type*} (v : ι → ℕ) (p : ℕ) (selected : ι → Prop) : Prop :=
  ∀ b : ι → ℤ, ∃ k : ℤ, ∀ i, selected i →
    (p:ℤ) ≤ 3*(((v i:ℤ)*k+b i)%(p:ℤ))

/-- Reserve a real starting time for all runners whose residues vanish.
Every other runner is certified on the finite time grid from that start. -/
theorem good_of_zero_residues (four : FourSpeed) {v : Fin 5 → ℕ} {p : ℕ} (hp : 0<p)
    (mono : StrictMono v) (pos : ∀ i, 0<v i) (o : Fin 5) (ho : ¬p ∣ v o)
    (grid : GridOn v p (fun i => ¬p ∣ v i)) : Good v := by
  intro s
  obtain ⟨τ,ht⟩ := four (fun j => v (o.succAbove j))
    (mono.injective.comp (Fin.succAbove_right_injective))
    (fun j => pos _) (fun j => s (o.succAbove j))
  obtain ⟨k,hk⟩ := time_on_modular_grid hp _ grid (fun i => s i+(v i:ℝ)*τ)
  refine ⟨τ+(k:ℝ)/p,fun i => ?_⟩
  rw [mul_add,← add_assoc]
  by_cases zero : p ∣ v i
  · have ne : i ≠ o := fun eq => ho (eq ▸ zero)
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq ne
    have old := ht j
    rw [hj] at old
    obtain ⟨n,lo,up⟩ := old
    have safe : Safe (1/6) (s i+(v i:ℝ)*τ) := ⟨n,by linarith,by linarith⟩
    obtain ⟨d,hd⟩ := zero
    have q : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    convert safe_add_int safe ((d:ℤ)*k) using 1
    rw [hd]
    push_cast
    field_simp
  · exact hk i zero

/-- The practical grid certificate for two equal or opposite residues.
The baseline is chosen so that the omitted runner exactly tracks the other
up to a sign at every grid time. -/
theorem good_of_aligned_pair {v : Fin 5 → ℕ} {p : ℕ} (hp : 0<p)
    (o j : Fin 5) (sgn : ℤ) (hs : sgn=1 ∨ sgn= -1)
    (different : (v o:ℤ)-sgn*v j ≠ 0)
    (coincide : (p:ℤ) ∣ (v o:ℤ)-sgn*v j) (ne : j≠o)
    (grid : GridOn v p (fun i => i≠o)) : Good v := by
  intro s
  let D : ℝ := (v o:ℝ)-(sgn:ℝ)*(v j:ℝ)
  have hn : D ≠ 0 := by dsimp [D]; exact_mod_cast different
  let τ : ℝ := ((sgn:ℝ)*s j-s o)/D
  obtain ⟨k,h⟩ := time_on_modular_grid hp _ grid (fun i => s i+(v i:ℝ)*τ)
  let t := τ+(k:ℝ)/p
  have safe (i) (hi : i≠o) : Safe (1/6) (s i+(v i:ℝ)*t) := by
    simpa [t,mul_add,add_assoc] using h i hi
  refine ⟨t,fun i => ?_⟩
  by_cases eq : i=o
  · subst i
    obtain ⟨d,hd⟩ := coincide
    have hD : D=(p:ℝ)*(d:ℝ) := by dsimp [D]; exact_mod_cast hd
    have hbase : s o+(v o:ℝ)*τ = (sgn:ℝ)*(s j+(v j:ℝ)*τ) := by
      have hc : D*τ=(sgn:ℝ)*s j - s o := by dsimp [τ]; field_simp
      dsimp [D] at hc
      linarith only [hc]
    have hdiff : ((v o:ℝ)-(sgn:ℝ)*(v j:ℝ))*((k:ℝ)/p)=(d:ℝ)*k := by
      change D*_=_
      rw [hD]
      field_simp
    have he : s o+(v o:ℝ)*t = (sgn:ℝ)*(s j+(v j:ℝ)*t)+(d:ℝ)*k := by
      dsimp [t]
      linear_combination hbase + hdiff
    rw [he]
    have hj := safe j ne
    rcases hs with rfl | rfl
    · simpa using safe_add_int hj (d*k)
    · simpa using safe_add_int (safe_neg hj) (d*k)
  · exact safe i eq

end
end Shifted
