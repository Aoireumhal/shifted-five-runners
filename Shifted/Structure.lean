module
public import Shifted
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Prime.Int

@[expose] public section
namespace Shifted
noncomputable section

theorem safe_neg {r x : ℝ} (h : Safe r x) : Safe r (-x) := by
  obtain ⟨j,hu,hv⟩ := h
  exact ⟨-j-1,by push_cast; linarith,by push_cast; linarith⟩

/-- Simultaneous approximation of four residues, with an explicit finite
    pigeonhole proof and a nonzero common multiplier of controlled height. -/
theorem small_four_residues (q : ℕ) (hq : 0 < q) (a : Fin 4 → ℕ) :
    ∃ m : ℤ, m ≠ 0 ∧ |m| ≤ 50625 ∧ ∃ w d : Fin 4 → ℤ, ∀ i,
      m*(a i:ℤ) = w i + (q:ℤ)*d i ∧ 15*|w i| < q := by
  let c (x : Fin 50626) (i : Fin 4) := (x.val*a i)%q
  have hc x i : c x i < q := Nat.mod_lt _ hq
  let bucket (x : Fin 50626) (i : Fin 4) : Fin 15 :=
    ⟨15*c x i/q, (Nat.div_lt_iff_lt_mul hq).2 (by nlinarith [hc x i])⟩
  have card : Fintype.card (Fin 4 → Fin 15) < Fintype.card (Fin 50626) := by
    simp
  obtain ⟨x,y,hxy,hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket card
  have xy : x.val ≠ y.val := by intro h; exact hxy (Fin.ext h)
  have xlt := x.isLt
  have ylt := y.isLt
  refine ⟨(x.val:ℤ)-y.val, by omega, abs_le.mpr ⟨by omega,by omega⟩,
    fun i => (c x i:ℤ)-c y i,
    fun i => (((x.val*a i)/q:ℕ):ℤ)-(((y.val*a i)/q:ℕ):ℤ), ?_⟩
  intro i
  constructor
  · have h1 : (c x i:ℤ)+(q:ℤ)*((x.val*a i/q:ℕ):ℤ) = (x.val:ℤ)*a i := by
      exact_mod_cast Nat.mod_add_div (x.val*a i) q
    have h2 : (c y i:ℤ)+(q:ℤ)*((y.val*a i/q:ℕ):ℤ) = (y.val:ℤ)*a i := by
      exact_mod_cast Nat.mod_add_div (y.val*a i) q
    linarith only [h1,h2]
  · have same : 15*c x i/q = 15*c y i/q := congrArg Fin.val (congrFun hbox i)
    have ex := Nat.mod_add_div (15*c x i) q
    have ey := Nat.mod_add_div (15*c y i) q
    rw [same] at ex
    have bx := Nat.mod_lt (15*c x i) hq
    have by' := Nat.mod_lt (15*c y i) hq
    rw [abs_sub_comm]
    rcases le_total (c x i) (c y i) with h|h
    · rw [abs_of_nonneg (by omega : (0:ℤ) ≤ (c y i:ℤ)-c x i)]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega

/-- The analytical four-speed estimate is invariant under changing signs of
    individual speeds together with their phases. -/
theorem four_signed_grid (four : FourSpeed) (q : ℕ) (hq : 0 < q)
    (w : Fin 4 → ℤ) (hi : Function.Injective (fun i => (w i).natAbs))
    (hp : ∀ i, w i ≠ 0) (hwidth : ∀ i, 15*|w i| ≤ q) (a : Fin 4 → ℝ) :
    ∃ k : ℤ, ∀ i, Safe (1/6) (a i + (w i:ℝ)*((k:ℝ)/q)) := by
  let b (i : Fin 4) := if w i < 0 then -a i else a i
  have hpos (i : Fin 4) : 0 < (w i).natAbs := Int.natAbs_pos.mpr (hp i)
  obtain ⟨u, hu⟩ := four (fun i => (w i).natAbs) hi hpos b
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hbound (i : Fin 4) : (0:ℝ) ≤ (w i).natAbs ∧ 15*((w i).natAbs:ℝ) ≤ q := by
    refine ⟨Nat.cast_nonneg _,?_⟩
    have h' : (15:ℤ)*((w i).natAbs:ℤ) ≤ q := by simpa using hwidth i
    exact_mod_cast h'
  obtain ⟨k,hk⟩ := four_to_grid hq' hbound hu
  refine ⟨k,?_⟩
  intro i
  by_cases h : w i < 0
  · have eq : ((w i).natAbs:ℤ) = -w i := by simp [abs_of_neg h]
    have he : ((w i).natAbs:ℝ) = -(w i:ℝ) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z:ℝ)) eq
    have hs := safe_neg (hk i)
    simpa [b,h,he,add_comm] using hs
  · have eq : ((w i).natAbs:ℤ) = w i := by simp [abs_of_nonneg (le_of_not_gt h)]
    have he : ((w i).natAbs:ℝ) = (w i:ℝ) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z:ℝ)) eq
    simpa [b,h,he] using hk i

/-- Four original speeds a, and an extra speed e. Synchronize the last pair
    to opposite phases on a rational time grid of period 1/(a_last+e).
    A bounded nondegenerate representative of that grid yields a good time. -/
theorem merge_pair (four : FourSpeed) (q e : ℕ) (a : Fin 4 → ℕ)
    (hq : 0 < q) (hsum : a 3 + e = q) (m : ℤ) (w d : Fin 4 → ℤ)
    (lift : ∀ i, m*(a i:ℤ) = w i+(q:ℤ)*d i)
    (hi : Function.Injective (fun i => (w i).natAbs)) (hp : ∀ i, w i ≠ 0)
    (small : ∀ i, 15*|w i| ≤ q) (s : Fin 4 → ℝ) (b : ℝ) :
    ∃ t : ℝ, (∀ i, Safe (1/6) (s i+(a i:ℝ)*t)) ∧ Safe (1/6) (b+(e:ℝ)*t) := by
  let τ : ℝ := -(s 3 + b)/q
  let phase (i : Fin 4) := s i + (a i:ℝ)*τ
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hsum' : (a 3:ℝ)+(e:ℝ) = q := by exact_mod_cast hsum
  obtain ⟨k, hk⟩ := four_signed_grid four q hq w hi hp small phase
  let t : ℝ := τ+(m:ℝ)*k/q
  have good (i : Fin 4) : Safe (1/6) (s i+(a i:ℝ)*t) := by
    have hi' : (m:ℝ)*(a i:ℝ) = (w i:ℝ)+(q:ℝ)*d i := by exact_mod_cast lift i
    convert safe_add_int (hk i) (d i*k) using 1
    dsimp [phase,t]
    push_cast
    field_simp
    linear_combination k * hi'
  refine ⟨t, good, ?_⟩
  convert safe_add_int (safe_neg (good 3)) (m*k) using 1
  push_cast
  have H : (s 3+(a 3:ℝ)*t) + (b+(e:ℝ)*t) = (m:ℝ)*k := by
    rw [show (s 3+(a 3:ℝ)*t)+(b+(e:ℝ)*t) = (s 3+b)+((a 3:ℝ)+(e:ℝ))*t by ring, hsum']
    dsimp [t,τ]
    field_simp
    ring
  linarith

/-- Every genuinely bad five-tuple has a nonzero bounded multiplier for
    which a residue vanishes, or two residues coincide up to sign. -/
theorem necessary_collision (four : FourSpeed) (q e : ℕ) (a : Fin 4 → ℕ)
    (hq : 0 < q) (hsum : a 3+e=q) (s : Fin 4 → ℝ) (b : ℝ)
    (bad : ¬ ∃ t : ℝ, (∀ i, Safe (1/6) (s i+(a i:ℝ)*t)) ∧ Safe (1/6) (b+(e:ℝ)*t)) :
    ∃ m : ℤ, m ≠ 0 ∧ |m| ≤ 50625 ∧
      ((∃ i, (q:ℤ) ∣ m*(a i:ℤ)) ∨ ∃ i j, i ≠ j ∧
       (((q:ℤ) ∣ m*((a i:ℤ)-a j)) ∨ ((q:ℤ) ∣ m*((a i:ℤ)+a j)))) := by
  obtain ⟨m, hm, bound, w, d, h⟩ := small_four_residues q hq a
  refine ⟨m,hm,bound,?_⟩
  by_cases hz : ∃ i, w i=0
  · obtain ⟨i,hi⟩ := hz
    left
    exact ⟨i,d i,by simpa [hi] using (h i).1⟩
  right
  have hn : ¬ Function.Injective (fun i => (w i).natAbs) := by
    intro hi
    exact bad (merge_pair four q e a hq hsum m w d (fun i => (h i).1) hi
      (fun i hzero => hz ⟨i,hzero⟩) (fun i => (h i).2.le) s b)
  simp only [Function.Injective, not_forall] at hn
  obtain ⟨i,j,eq,ne⟩ := hn
  have eq' : |w i| = |w j| := by simpa using congrArg (fun n : ℕ => (n:ℤ)) eq
  rcases abs_eq_abs.mp eq' with ha | ha
  · refine ⟨i,j,ne,Or.inl ⟨d i-d j,?_⟩⟩
    linear_combination (h i).1 - (h j).1 + ha
  · refine ⟨i,j,ne,Or.inr ⟨d i+d j,?_⟩⟩
    linear_combination (h i).1 + (h j).1 + ha

/-- If the two greatest speeds have prime sum above 15^4 the shifted
    conjecture holds for this complete infinite class, given the established
    four-speed assertion. -/
theorem large_prime_sum (four : FourSpeed) (q e : ℕ) (a : Fin 4 → ℕ)
    (prime : q.Prime) (large : 50625 < q) (hsum : a 3+e=q)
    (hi : Function.Injective a) (pos : ∀ i, 0 < a i)
    (below : ∀ i, 2*a i < q) (s : Fin 4 → ℝ) (b : ℝ) :
    ∃ t : ℝ, (∀ i, Safe (1/6) (s i+(a i:ℝ)*t)) ∧ Safe (1/6) (b+(e:ℝ)*t) := by
  by_contra bad
  obtain ⟨m,hm,bound,hcol⟩ := necessary_collision four q e a prime.pos hsum s b bad
  have pl : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp prime
  have big : (50625:ℤ) < q := by exact_mod_cast large
  have ndm : ¬(q:ℤ) ∣ m := by
    intro dm
    linarith [Int.le_abs_of_dvd hm dm]
  have impossible (x : ℤ) (hx : x ≠ 0) (small : |x| < q) (d : (q:ℤ) ∣ m*x) : False :=
    not_le_of_gt small (Int.le_abs_of_dvd hx ((pl.dvd_or_dvd d).resolve_left ndm))
  have hp (i) : (0:ℤ) < a i := by exact_mod_cast pos i
  have hb (i) : (2:ℤ)*a i < q := by exact_mod_cast below i
  rcases hcol with ⟨i,hd⟩ | ⟨i,j,hij,hd|hd⟩
  · apply impossible _ (ne_of_gt (hp i)) _ hd
    rw [abs_of_pos (hp i)]
    linarith [hp i,hb i]
  · have hne : (a i:ℤ) ≠ a j := by exact_mod_cast fun h => hij (hi h)
    apply impossible _ (sub_ne_zero.mpr hne) _ hd
    exact abs_lt.mpr ⟨by linarith [hb j,hp i,hp j],by linarith [hb i,hp i,hp j]⟩
  · apply impossible _ (by linarith [hp i,hp j]) _ hd
    rw [abs_of_pos (by linarith [hp i,hp j])]
    linarith [hb i,hb j]
end
end Shifted
