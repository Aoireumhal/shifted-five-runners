module
public import Shifted.RealApproximation
public import Shifted.RealGap
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace Shifted
noncomputable section

def CommensurableSpeeds (v : Fin 5 → ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∃ u : Fin 5 → ℕ, ∀ i, v i=c*(u i:ℝ)

theorem real_good_scale {v : Fin 5 → ℝ} {r d : ℝ} (pd : 0<d) :
    RealGoodAt (fun i => d*v i) r ↔ RealGoodAt v r := by
  constructor
  · intro good s
    obtain ⟨t,ht⟩ := good s
    exact ⟨d*t,fun i => by simpa [mul_assoc,mul_left_comm,mul_comm] using ht i⟩
  · intro good s
    obtain ⟨t,ht⟩ := good s
    refine ⟨t/d,fun i => ?_⟩
    rw [show d*v i*(t/d)=v i*t by field_simp]
    exact ht i

theorem finite_positive_margin {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (h : ∀i,0<f i) :
    ∃ δ : ℝ, 0<δ ∧ ∀ i, δ≤f i := by
  classical
  let xs := Finset.univ.image f
  have ne : xs.Nonempty := Finset.univ_nonempty.image _
  let δ := xs.min' ne
  have pop : δ∈xs := Finset.min'_mem xs ne
  obtain ⟨j,_,id⟩ := Finset.mem_image.mp pop
  refine ⟨δ,id ▸ h j,fun i => ?_⟩
  exact Finset.min'_le xs _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

/-- There are only finitely many integer directions of a given height. -/
theorem bounded_directions_separated {v : Fin 5 → ℝ} (no : ¬CommensurableSpeeds v) (N : ℕ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ u : Fin 5 → ℕ, (∀ i,u i≤N) → 0<u 0 →
      ∃ i, δ≤|(u 0:ℝ)*v i-(u i:ℝ)| := by
  classical
  let I := Fin 5 → Fin (N+1)
  have one (b : I) : ∃ z : ℝ, 0<z ∧ (0<(b 0).val →
      ∃ i, z≤|((b 0).val:ℝ)*v i-((b i).val:ℝ)|) := by
    by_cases b0 : 0<(b 0).val
    · have off : ∃ i, ((b 0).val:ℝ)*v i≠((b i).val:ℝ) := by
        by_contra! eq
        have positive : (0:ℝ)<(b 0).val := by exact_mod_cast b0
        apply no
        refine ⟨1/(b 0).val,by positivity,fun i => (b i).val,fun i => ?_⟩
        have nonzero := positive.ne'
        field_simp
        nlinarith only [eq i]
      obtain ⟨i,diff⟩ := off
      exact ⟨_,abs_pos.mpr (sub_ne_zero.mpr diff),fun _ => ⟨i,le_rfl⟩⟩
    · exact ⟨1,by norm_num,fun h => (b0 h).elim⟩
  choose z zp zz using one
  obtain ⟨δ,dp,below⟩ := finite_positive_margin z zp
  refine ⟨δ,dp,fun u cap u0 => ?_⟩
  let b (i : Fin 5) : Fin (N+1) := ⟨u i,by have := cap i;omega⟩
  obtain ⟨i,lt⟩ := zz b u0
  exact ⟨i,(below b).trans lt⟩

theorem integer_primitive_factor (v : Fin 5 → ℕ) (mono : StrictMono v) (pos : ∀i,0<v i) :
    ∃ (g : ℕ) (u : Fin 5 → ℕ), 0<g ∧ StrictMono u ∧ (∀i,0<u i) ∧ Primitive u ∧ ∀i,g*u i=v i := by
  let g := Finset.univ.gcd v
  have divides (i : Fin 5) : g∣v i := Finset.gcd_dvd (Finset.mem_univ i)
  have gp : 0<g := Nat.pos_of_dvd_of_pos (divides 0) (pos 0)
  let u (i : Fin 5) := v i/g
  have recover (i : Fin 5) : g*u i=v i := Nat.mul_div_cancel' (divides i)
  refine ⟨g,u,gp,?_,?_,?_,recover⟩
  · intro i j ij
    have h := mono ij
    rw [←recover i,←recover j] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · intro i
    have h := pos i
    rw [←recover i] at h
    exact Nat.pos_of_mul_pos_left h
  · intro d hd
    have h : g*d∣g := Finset.dvd_gcd (fun i _ => recover i ▸ Nat.mul_dvd_mul_left g (hd i))
    have h' : g*d∣g*1 := by simpa using h
    exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_left gp h')

theorem bounded_integer_time {v : Fin 5 → ℕ} {r : ℝ} (good : RealGoodAt (fun i => (v i:ℝ)) r)
    (s : Fin 5 → ℝ) : ∃ t : ℝ, 0≤t ∧ t≤1 ∧ ∀i,Safe r (s i+(v i:ℝ)*t) := by
  obtain ⟨t,h⟩ := good s
  have lo := Int.floor_le t
  have hi := Int.lt_floor_add_one t
  refine ⟨t-(⌊t⌋:ℝ),by linarith,by linarith,fun i => ?_⟩
  have old := safe_add_int (h i) (-((v i:ℤ)*⌊t⌋))
  convert old using 1
  push_cast
  ring

end
end Shifted
