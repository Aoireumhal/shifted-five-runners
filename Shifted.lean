module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin

/-! A point of the unit circle is represented by any real lift. -/
@[expose] public section
namespace Shifted
noncomputable section

/-- A lift lies at distance at least r from the nearest integer. -/
def Safe (r x : ℝ) : Prop := ∃ k : ℤ, (k : ℝ) + r ≤ x ∧ x ≤ k + 1 - r

theorem safe_iff (r x : ℝ) :
    Safe r x ↔ ∀ k : ℤ, r ≤ |x - k| := by
  constructor
  · rintro ⟨n, hn, hu⟩ k
    by_cases hk : k ≤ n
    · have h : (k : ℝ) ≤ n := by exact_mod_cast hk
      exact le_trans (by linarith) (le_abs_self _)
    · have hk' : n + 1 ≤ k := by omega
      have h : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk'
      exact le_trans (by linarith) (neg_le_abs _)
  · intro h
    let n := ⌊x⌋
    have hlo : (n : ℝ) ≤ x := Int.floor_le _
    have hhi : x < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have ha := h n
    have hb := h (n+1)
    push_cast at hb
    rw [abs_of_nonneg (by linarith)] at ha
    rw [abs_of_nonpos (by linarith)] at hb
    exact ⟨n, by linarith, by linarith⟩

/-- At every point one can move by at most r in either direction to become safe. -/
theorem nearest_safe {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 1/2) (x : ℝ) :
    ∃ u : ℝ, -r ≤ u ∧ u ≤ r ∧ Safe r (x+u) := by
  let n := ⌊x⌋
  have hlo : (n : ℝ) ≤ x := Int.floor_le _
  have hhi : x < (n : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases hl : x < (n : ℝ) + r
  · exact ⟨n+r-x, by linarith, by linarith, n, by linarith, by linarith⟩
  by_cases hu : (n : ℝ)+1-r < x
  · exact ⟨(n:ℝ)+1-r-x, by linarith, by linarith, n, by linarith, by linarith⟩
  exact ⟨0, by linarith, hr, n, by linarith, by linarith⟩

/-- Admit one extra runner by moving the old good time at most r/w.
    All old speeds are in [0,V] and their clearance at that time is a. -/
theorem extend {ι : Type*} {v s : ι → ℝ} {a r V w t q : ℝ}
    (hr : 0 ≤ r) (hh : r ≤ 1/2) (hw : 0 < w)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ V)
    (hmargin : V*r ≤ (a-r)*w)
    (hold : ∀ i, Safe a (s i + v i*t)) :
    ∃ t' : ℝ, (∀ i, Safe r (s i + v i*t')) ∧ Safe r (q+w*t') := by
  obtain ⟨u, h₁, h₂, hu⟩ := nearest_safe hr hh (q+w*t)
  refine ⟨t + u / w, ?_, ?_⟩
  · intro i
    obtain ⟨n, hn, hn'⟩ := hold i
    obtain ⟨hvi, hVi⟩ := hv i
    have hu1 := mul_le_mul_of_nonneg_left h₁ hvi
    have hu2 := mul_le_mul_of_nonneg_left h₂ hvi
    have hproduct := mul_le_mul_of_nonneg_right hVi hr
    refine ⟨n, ?_, ?_⟩
    · rw [mul_add, ← mul_div_assoc]
      have : r-a ≤ v i*u/w := (le_div_iff₀ hw).2 (by nlinarith)
      linarith
    · rw [mul_add, ← mul_div_assoc]
      have : v i*u/w ≤ a-r := (div_le_iff₀ hw).2 (by nlinarith)
      linarith
  · convert hu using 1
    field_simp
    ring

/-- Adding a full integer turn leaves safety unchanged. -/
theorem safe_add_int {r x : ℝ} (h : Safe r x) (k : ℤ) : Safe r (x+k) := by
  obtain ⟨j, hl, hu⟩ := h
  exact ⟨j+k, by push_cast; linarith, by push_cast; linarith⟩

theorem safe_at_antipodes (x : ℝ) :
    ∃ m : ℤ, (m = 0 ∨ m = 1) ∧ Safe (1/4) (x+m/2) := by
  let n := ⌊x⌋
  have hlo : (n:ℝ) ≤ x := Int.floor_le _
  have hhi : x < (n:ℝ)+1 := Int.lt_floor_add_one _
  by_cases hl : x < (n:ℝ)+1/4
  · exact ⟨1, Or.inr rfl, n, by push_cast; linarith, by push_cast; linarith⟩
  by_cases hu : x ≤ (n:ℝ)+3/4
  · exact ⟨0, Or.inl rfl, n, by push_cast; linarith, by push_cast; linarith⟩
  exact ⟨1, Or.inr rfl, n+1, by push_cast; linarith, by push_cast; linarith⟩

/-- The clearance bound works for a dyadic template of any length, any phases. -/
theorem dyadic_safe (n : ℕ) (s : ℕ → ℝ) :
    ∃ t : ℝ, ∀ j < n, Safe (1/4) (s j + (2:ℝ)^j*t) := by
  induction n generalizing s with
  | zero => exact ⟨0, by omega⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih (fun j => s (j+1))
    obtain ⟨m, _, hm⟩ := safe_at_antipodes (s 0 + t/2)
    refine ⟨(t+m)/2, ?_⟩
    intro j hj
    cases j with
    | zero =>
      convert hm using 1
      ring
    | succ j =>
      have h := safe_add_int (ht j (by omega)) ((2:ℤ)^j*m)
      convert h using 1
      push_cast
      rw [pow_succ]
      ring

/-- Replacing each template speed by a speed congruent to it modulo 97
    preserves a strict 1/6 clearance after rounding the chosen time. -/
theorem dyadic_mod97 {v : Fin 5 → ℕ} (s : Fin 5 → ℝ)
    (hv : ∀ i, ∃ d : ℤ, (v i : ℤ) = (2:ℤ)^i.val + 97*d) :
    ∃ k : ℤ, ∀ i, Safe (1/6) (s i + (v i:ℝ)*(k/97)) := by
  let S : ℕ → ℝ := fun j => if hj : j < 5 then s ⟨j,hj⟩ else 0
  obtain ⟨t, ht⟩ := dyadic_safe 5 S
  let k := ⌊97*t+1/2⌋
  have kl : (k:ℝ) ≤ 97*t+1/2 := Int.floor_le _
  have kr : 97*t+1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨k, ?_⟩
  intro i
  have h := ht i.val i.isLt
  simp [S, i.isLt] at h
  obtain ⟨j, ja, jb⟩ := h
  have hlo : 0 ≤ (2:ℝ)^i.val := by positivity
  have hhi : (2:ℝ)^i.val ≤ 16 := by fin_cases i <;> norm_num
  have l := mul_nonneg hlo (sub_nonneg.mpr kl)
  have u := mul_nonneg hlo (sub_nonneg.mpr kr.le)
  obtain ⟨d, hd⟩ := hv i
  have hv' : (v i:ℝ) = (2:ℝ)^i.val+97*(d:ℝ) := by exact_mod_cast hd
  have hh : Safe (1/6) (s i+(2:ℝ)^i.val*(k/97)) :=
    ⟨j, by nlinarith, by nlinarith⟩
  have h' := safe_add_int hh (d*k)
  convert h' using 1
  rw [hv']
  push_cast
  ring

/-- The input here is precisely a four-runner good time, as supplied for arbitrary
    phases by Alcántara–Criado–Santos' published four-speed theorem. -/
theorem fifth_at_least_fivefold {v s : Fin 4 → ℝ} {V w t q : ℝ}
    (hw : 0 < w) (hgap : 5*V ≤ w) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ V)
    (hold : ∀ i, Safe (1/5) (s i + v i*t)) :
    ∃ t' : ℝ, (∀ i, Safe (1/6) (s i + v i*t')) ∧ Safe (1/6) (q+w*t') :=
  extend (by norm_num) (by norm_num) hw hv (by linarith) hold

def canonical (i : Fin 5) : ℕ :=
  match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5

def phase (i : Fin 5) : ℝ :=
  (match i with | 0 => 0 | 1 => 46 | 2 => 38 | 3 => 47 | 4 => 72) / 94

def Close (r x : ℝ) : Prop := ∃ k : ℤ, |x-k| ≤ r

/-- Direct rational interval cover, including every time at the boundaries. -/
theorem canonical_unit_upper (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ i : Fin 5, Close (15/94) (phase i + (canonical i:ℝ)*t) := by
  by_cases h0 : t ≤ 15/94
  · refine ⟨0, 0, ?_⟩
    rw [abs_le]
    norm_num [canonical,phase]
    constructor <;> linarith
  by_cases h1 : t ≤ 71/282
  · refine ⟨2, 1, ?_⟩
    rw [abs_le]
    norm_num [canonical,phase]
    constructor <;> linarith
  by_cases h2 : t ≤ 63/188
  · refine ⟨1, 1, ?_⟩
    rw [abs_le]
    norm_num [canonical,phase]
    constructor <;> linarith
  by_cases h3 : t ≤ 39/94
  · refine ⟨3, 2, ?_⟩
    rw [abs_le]
    norm_num [canonical,phase]
    constructor <;> linarith
  by_cases h4 : t ≤ 45/94
  · refine ⟨4, 3, ?_⟩
    rw [abs_le]
    norm_num [canonical,phase]
    constructor <;> linarith
  by_cases h5 : t ≤ 55/94
  · refine ⟨2, 2, ?_⟩
    rw [abs_le]
    norm_num [canonical,phase]
    constructor <;> linarith
  by_cases h6 : t ≤ 125/188
  · refine ⟨3, 3, ?_⟩
    rw [abs_le]
    norm_num [canonical,phase]
    constructor <;> linarith
  by_cases h7 : t ≤ 319/470
  · refine ⟨4, 4, ?_⟩
    rw [abs_le]
    norm_num [canonical,phase]
    constructor <;> linarith
  by_cases h8 : t ≤ 157/188
  · refine ⟨1, 2, ?_⟩
    rw [abs_le]
    norm_num [canonical,phase]
    constructor <;> linarith
  by_cases h9 : t ≤ 259/282
  · refine ⟨2, 3, ?_⟩
    rw [abs_le]
    norm_num [canonical,phase]
    constructor <;> linarith
  refine ⟨0, 1, ?_⟩
  rw [abs_le]
  norm_num [canonical,phase]
  constructor <;> linarith

theorem canonical_upper (t : ℝ) :
    ∃ i : Fin 5, Close (15/94) (phase i + (canonical i:ℝ)*t) := by
  let k := ⌊t⌋
  have lo : (k:ℝ) ≤ t := Int.floor_le _
  have hi : t < (k:ℝ)+1 := Int.lt_floor_add_one _
  obtain ⟨i,j,h⟩ := canonical_unit_upper (t-k) (by linarith) (by linarith)
  refine ⟨i, j + (canonical i:ℤ)*k, ?_⟩
  convert h using 2
  push_cast
  ring

theorem canonical_attains :
    ∀ i : Fin 5, Safe (15/94) (phase i + (canonical i:ℝ)*(39/94)) := by
  intro i
  fin_cases i
  · exact ⟨0,by norm_num [phase,canonical],by norm_num [phase,canonical]⟩
  · exact ⟨1,by norm_num [phase,canonical],by norm_num [phase,canonical]⟩
  · exact ⟨1,by norm_num [phase,canonical],by norm_num [phase,canonical]⟩
  · exact ⟨2,by norm_num [phase,canonical],by norm_num [phase,canonical]⟩
  · exact ⟨2,by norm_num [phase,canonical],by norm_num [phase,canonical]⟩

def Good (v : Fin 5 → ℕ) : Prop :=
  ∀ s : Fin 5 → ℝ, ∃ t : ℝ, ∀ i, Safe (1/6) (s i + (v i:ℝ)*t)

/-- Clearance for an arbitrary (possibly noncommensurable) real velocity vector. -/
def RealGoodAt (v : Fin 5 → ℝ) (r : ℝ) := ∀ s : Fin 5 → ℝ, ∃ t : ℝ, ∀ i, Safe r (s i+v i*t)

def Primitive (v : Fin 5 → ℕ) : Prop :=
  ∀ d : ℕ, (∀ i, d ∣ v i) → d = 1

/-- Precise research target. This definition does not assert a proof. -/
def UniqueException : Prop :=
  ∀ v : Fin 5 → ℕ, StrictMono v → (∀ i, 0 < v i) → Primitive v →
    (¬Good v ↔ v = canonical)

theorem canonical_is_bad : ¬ Good canonical := by
  intro h
  obtain ⟨t,ht⟩ := h phase
  obtain ⟨i, k, hk⟩ := canonical_upper t
  have hg := (safe_iff _ _).mp (ht i) k
  linarith

theorem good_dyadic_mod97 {v : Fin 5 → ℕ}
    (hv : ∀ i, ∃ d : ℤ, (v i : ℤ) = (2:ℤ)^i.val + 97*d) : Good v := by
  intro s
  obtain ⟨k, hk⟩ := dyadic_mod97 s hv
  exact ⟨k/97,hk⟩


/-- A finite modular test suffices for every real choice of initial positions.
    A successful test transfers unchanged to all speeds in the same residue classes. -/
theorem time_on_modular_grid {ι : Type*} {p : ℕ} (hp : 0 < p) {v : ι → ℕ}
    (selected : ι → Prop)
    (grid : ∀ b : ι → ℤ, ∃ k : ℤ, ∀ i, selected i →
      (p:ℤ) ≤ 3 * (((v i:ℤ)*k+b i) % (p:ℤ))) (s : ι → ℝ) :
    ∃ k : ℤ, ∀ i, selected i → Safe (1/6) (s i+(v i:ℝ)*((k:ℝ)/p)) := by
  let b (i : ι) : ℤ := ⌊(p:ℝ)*s i+(p:ℝ)/6⌋
  obtain ⟨k, hk⟩ := grid b
  refine ⟨k, ?_⟩
  intro i selected_i
  let z : ℤ := (v i:ℤ)*k+b i
  let q : ℤ := z/p
  let d : ℤ := z%p
  have hpi : (0:ℤ) < p := by exact_mod_cast hp
  have hpr : (0:ℝ) < p := by exact_mod_cast hp
  have hm : (p:ℤ)*q+d = z := by
    have he := Int.emod_add_mul_ediv z (p:ℤ)
    dsimp [q,d]
    omega
  have hr : d < (p:ℤ) := Int.emod_lt_of_pos _ hpi
  have HD : (p:ℤ) ≤ 3*d := hk i selected_i
  have hm' : (p:ℝ)*(q:ℝ)+(d:ℝ) = (v i:ℝ)*k + (b i:ℝ) := by exact_mod_cast hm
  have hr' : (d:ℝ) + 1 ≤ (p:ℝ) := by exact_mod_cast (show d+1 ≤ (p:ℤ) by omega)
  have HD' : (p:ℝ) ≤ 3*(d:ℝ) := by exact_mod_cast HD
  have hlo : (b i:ℝ) ≤ (p:ℝ)*s i+(p:ℝ)/6 := Int.floor_le _
  have hup : (p:ℝ)*s i+(p:ℝ)/6 < (b i:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨q, ?_, ?_⟩
  · rw [← mul_div_assoc]
    have h : ((q:ℝ)+1/6 - s i) ≤ (v i:ℝ)*k/p :=
      (le_div_iff₀ hpr).2 (by nlinarith)
    linarith
  · rw [← mul_div_assoc]
    have h : (v i:ℝ)*k/p ≤ (q:ℝ)+1-1/6-s i :=
      (div_le_iff₀ hpr).2 (by nlinarith)
    linarith


theorem good_of_modular_grid {p : ℕ} (hp : 0 < p) {v : Fin 5 → ℕ}
    (grid : ∀ b : Fin 5 → ℤ, ∃ k : ℤ, ∀ i,
      (p:ℤ) ≤ 3 * (((v i:ℤ)*k+b i) % (p:ℤ))) : Good v := by
  intro s
  obtain ⟨k,h⟩ := time_on_modular_grid hp (v:=v) (fun _ => True)
    (fun b => (grid b).imp (fun k hk i _ => hk i)) s
  exact ⟨(k:ℝ)/p,fun i => h i trivial⟩

/-- Round an arbitrary good time for four effective speeds to a grid. The
    effective speeds are nonnegative here; symmetry gives the signed version. -/
theorem four_to_grid {w a : Fin 4 → ℝ} {p u : ℝ} (hp : 0 < p)
    (hw : ∀ i, 0 ≤ w i ∧ 15*w i ≤ p)
    (hu : ∀ i, Safe (1/5) (a i+w i*u)) :
    ∃ k : ℤ, ∀ i, Safe (1/6) (a i+w i*(k/p)) := by
  let k := ⌊p*u+1/2⌋
  have kl : (k:ℝ) ≤ p*u+1/2 := Int.floor_le _
  have kr : p*u+1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨k, ?_⟩
  intro i
  obtain ⟨j, ja, jb⟩ := hu i
  obtain ⟨low,high⟩ := hw i
  have l := mul_nonneg low (sub_nonneg.mpr kl)
  have h := mul_nonneg low (sub_nonneg.mpr kr.le)
  have ja' := mul_le_mul_of_nonneg_right ja hp.le
  have jb' := mul_le_mul_of_nonneg_right jb hp.le
  refine ⟨j, ?_, ?_⟩
  · rw [← mul_div_assoc]
    have h' : (j:ℝ)+1/6-a i ≤ w i*k/p := (le_div_iff₀ hp).2 (by nlinarith)
    linarith
  · rw [← mul_div_assoc]
    have h' : w i*k/p ≤ (j:ℝ)+1-1/6-a i := (div_le_iff₀ hp).2 (by nlinarith)
    linarith

/-- Published four-speed assertion, only as an explicit argument to the
    geometric reduction. All phases are real and speeds must be distinct positive
    integers. The cited computational four-speed proof is not assumed as an axiom. -/
def FourSpeed : Prop := ∀ w : Fin 4 → ℕ, Function.Injective w → (∀ i, 0 < w i) →
  ∀ a : Fin 4 → ℝ, ∃ u : ℝ, ∀ i, Safe (1/5) (a i+(w i:ℝ)*u)

/-- A reference speed m and four speeds m+wᵢ with 15*wᵢ ≤ m. -/
theorem close_cluster (four : FourSpeed) {m : ℕ} (hm : 0 < m)
    {w : Fin 4 → ℕ} (hi : Function.Injective w) (hp : ∀ i, 0 < w i)
    (hwidth : ∀ i, 15*w i ≤ m) (base : ℝ) (s : Fin 4 → ℝ) :
    ∃ t : ℝ, Safe (1/6) (base+(m:ℝ)*t) ∧
      ∀ i, Safe (1/6) (s i+((m:ℝ)+(w i:ℝ))*t) := by
  let τ : ℝ := (1/2-base)/m
  let a (i : Fin 4) := s i + ((m:ℝ)+(w i:ℝ))*τ
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  obtain ⟨u, hu⟩ := four w hi hp a
  have hbound (i : Fin 4) : (0:ℝ) ≤ w i ∧ 15*(w i:ℝ) ≤ m :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast hwidth i⟩
  obtain ⟨k, hk⟩ := four_to_grid hm' hbound hu
  refine ⟨τ + k/m, ?_, ?_⟩
  · have hb : Safe (1/6) (1/2:ℝ) := ⟨0, by norm_num, by norm_num⟩
    convert safe_add_int hb k using 1
    dsimp [τ]
    field_simp
    ring
  · intro i
    convert safe_add_int (hk i) k using 1
    dsimp [a]
    field_simp
    ring

end
end Shifted
