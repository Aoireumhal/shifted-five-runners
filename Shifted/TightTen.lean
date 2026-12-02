module
public import Shifted.Height
public import Shifted.Cert

@[expose] public section
namespace Shifted
noncomputable section

/-- Three consecutive speeds attain a quarter circle for every set of phases. -/
theorem three_consecutive_quarter (s₁ s₂ s₃ : ℝ) : ∃ t : ℝ,
    Safe (1/4) (s₁+t) ∧ Safe (1/4) (s₂+2*t) ∧ Safe (1/4) (s₃+3*t) := by
  let τ := 1/4-s₁
  let b := s₂+2*τ
  let d := s₃+3*τ
  have first (u : ℝ) (lo : 0≤u) (hi : u≤1/2) : Safe (1/4) (s₁+(τ+u)) :=
    ⟨0,by dsimp [τ]; linarith,by dsimp [τ];linarith⟩
  by_cases hb : Safe (1/4) b
  · obtain ⟨m,hm,hd⟩ := safe_at_antipodes d
    refine ⟨τ+(m:ℝ)/2,first _ (by rcases hm with rfl|rfl <;> norm_num)
      (by rcases hm with rfl|rfl <;> norm_num),?_,?_⟩
    · convert safe_add_int hb m using 1
      dsimp [b];ring
    · convert safe_add_int hd m using 1
      dsimp [d];ring
  · rw [safe_iff] at hb
    push Not at hb
    obtain ⟨j,hj⟩ := hb
    have bounds := abs_lt.mp hj
    let u : ℝ := ((j:ℝ)+1/4-b)/2
    have lo : 0≤u := by dsimp [u];linarith [bounds.2]
    have hi : u≤1/4 := by dsimp [u];linarith [bounds.1]
    obtain ⟨m,hm,h⟩ := safe_at_antipodes (d+3*u)
    have mlo : (0:ℝ)≤m := by rcases hm with rfl|rfl <;> norm_num
    have mhi : (m:ℝ)≤1 := by rcases hm with rfl|rfl <;> norm_num
    refine ⟨τ+(u+(m:ℝ)/6),first _ (by linarith) (by linarith),?_,?_⟩
    · refine ⟨j,?_,?_⟩ <;> dsimp [u,b] <;> linarith
    · convert h using 1;dsimp [d];ring

/-- Three rotations with spacing between one quarter and one half cover every
initial phase by a translate of the safe closed semicircle. -/
theorem three_shifts_quarter (s η : ℝ) (lo : 1/4≤η) (hi : η≤1/2) :
    ∃ m : ℤ, Safe (1/4) (s+m*η) := by
  by_cases h : Safe (1/4) s
  · exact ⟨0,by simpa using h⟩
  rw [safe_iff] at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  have bd := abs_lt.mp hj
  by_cases plus : (j:ℝ)+1/4≤s+η
  · exact ⟨1,j,by push_cast;linarith,by push_cast;linarith [bd.2]⟩
  · exact ⟨2,j,by push_cast;linarith [bd.1],by push_cast;linarith⟩

/-- Start with speeds g,2g,3g. Shifts by k/g preserve this triple, and an
explicit nontrivial shift of the fourth reaches the safe semicircle. -/
theorem scaled_three_and_one (g w : ℕ) (hg : 0<g) (step turns : ℤ)
    (lo : (1/4:ℝ)≤(w:ℝ)*step/g-turns) (hi : (w:ℝ)*step/g-turns≤1/2)
    (s₁ s₂ s₃ s₄ : ℝ) : ∃ t : ℝ, Safe (1/4) (s₁+g*t) ∧
     Safe (1/4) (s₂+2*g*t) ∧ Safe (1/4) (s₃+3*g*t) ∧ Safe (1/4) (s₄+w*t) := by
  obtain ⟨x,h₁,h₂,h₃⟩ := three_consecutive_quarter s₁ s₂ s₃
  obtain ⟨m,hm⟩ := three_shifts_quarter (s₄+(w:ℝ)*x/g) _ lo hi
  have gn : (g:ℝ)≠0 := by exact_mod_cast hg.ne'
  refine ⟨(x+(m:ℝ)*step)/g,?_,?_,?_,?_⟩
  · convert safe_add_int h₁ (m*step) using 1
    push_cast;field_simp;ring
  · convert safe_add_int h₂ (2*m*step) using 1
    push_cast;field_simp;ring
  · convert safe_add_int h₃ (3*m*step) using 1
    push_cast;field_simp;ring
  · convert safe_add_int hm (m*turns) using 1
    push_cast;field_simp;ring

def oriented (w : ℤ) (s : ℝ) := if w<0 then -s else s

theorem safe_of_oriented {r s t : ℝ} (w : ℤ)
    (h : Safe r (oriented w s+(w.natAbs:ℝ)*t)) : Safe r (s+(w:ℝ)*t) := by
  by_cases neg : w<0
  · have hn : (w.natAbs:ℤ)= -w := by simp [abs_of_neg neg]
    have hr : (w.natAbs:ℝ)= -(w:ℝ) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z:ℝ)) hn
    simpa [oriented,neg,hr,add_comm] using safe_neg h
  · have hn : (w.natAbs:ℤ)=w := by simp [abs_of_nonneg (le_of_not_gt neg)]
    have hr : (w.natAbs:ℝ)=(w:ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) hn
    simpa [oriented,neg,hr] using h

def SignedQuarter (w : Fin 4 → ℤ) : Prop :=
  ∀ s : Fin 4 → ℝ, ∃ t : ℝ, ∀ i, Safe (1/4) (s i+(w i:ℝ)*t)

theorem signed_quarter_of_template (w : Fin 4 → ℤ) (a b c d : Fin 4) (g : ℕ)
    (cover : ∀ i : Fin 4, i=a ∨ i=b ∨ i=c ∨ i=d)
    (gpos : 0<g) (w₁ : (w a).natAbs=g) (w₂ : (w b).natAbs=2*g) (w₃ : (w c).natAbs=3*g)
    (step turns : ℤ) (lo : (1/4:ℝ)≤((w d).natAbs:ℝ)*step/g-turns)
    (hi : ((w d).natAbs:ℝ)*step/g-turns≤1/2) : SignedQuarter w := by
  intro s
  let phase (i : Fin 4) := oriented (w i) (s i)
  obtain ⟨t,ha,hb,hc,hd⟩ := scaled_three_and_one g (w d).natAbs gpos step turns lo hi
    (phase a) (phase b) (phase c) (phase d)
  refine ⟨t,fun i => safe_of_oriented (w i) ?_⟩
  change Safe _ (phase i+_*t)
  rcases cover i with rfl|rfl|rfl|rfl
  · simpa [w₁] using ha
  · simpa [w₂] using hb
  · simpa [w₃] using hc
  · exact hd
/-- The quarter-strength projection for the last ten finite exceptions of
the first modular sieve. The projected four-runner statement is supplied by
the explicit three-consecutive template above. -/
theorem plane_quarter_of_projected {v : Fin 5 → ℕ} {d : Fin 5 → ℤ}
    (mono : StrictMono v) (pos : ∀ i, 0<v i) (o : Fin 5) (a b : ℤ)
    (quarter : SignedQuarter (fun j => a*(v (o.succAbove j):ℤ)+b*d (o.succAbove j)))
    (case : let w (i : Fin 5) := a*(v i:ℤ)+b*d i
            w o=0 ∨ ∃ j : Fin 4, w o=w (o.succAbove j) ∨ w o= -w (o.succAbove j)) :
    ∀ s : Fin 5 → ℝ, ∃ x y : ℝ, ∀ i, Safe (1/4) (s i+(v i:ℝ)*x+(d i:ℝ)*y) := by
  let w (i : Fin 5) : ℤ := a*(v i:ℤ) + b*d i
  change w o = 0 ∨ ∃ j : Fin 4, w o=w (o.succAbove j) ∨ w o= -w (o.succAbove j) at case
  intro s
  have start (x : ℝ) : ∃ t : ℝ, ∀ j : Fin 4,
      Safe (1/4) (s (o.succAbove j)+(v (o.succAbove j):ℝ)*x+(w (o.succAbove j):ℝ)*t) :=
    quarter
      (fun j => s (o.succAbove j)+(v (o.succAbove j):ℝ)*x)
  have assemble (x t : ℝ)
      (h : ∀ j : Fin 4, Safe (1/4) (s (o.succAbove j)+(v (o.succAbove j):ℝ)*x+
        (w (o.succAbove j):ℝ)*t))
      (ho : Safe (1/4) (s o+(v o:ℝ)*x+(w o:ℝ)*t)) :
      ∃ x y : ℝ, ∀ i, Safe (1/4) (s i+(v i:ℝ)*x+(d i:ℝ)*y) := by
    refine ⟨x+(a:ℝ)*t,(b:ℝ)*t,fun i => ?_⟩
    have he : s i+(v i:ℝ)*(x+(a:ℝ)*t)+(d i:ℝ)*((b:ℝ)*t)
        = s i+(v i:ℝ)*x+(w i:ℝ)*t := by dsimp [w]; push_cast; ring
    rw [he]
    rcases o.eq_self_or_eq_succAbove i with rfl|⟨j,rfl⟩
    · exact ho
    · exact h j
  rcases case with zero|⟨j,eq|eq⟩
  · let x : ℝ := (1/2-s o)/(v o:ℝ)
    have vo : (v o:ℝ)≠0 := by exact_mod_cast (pos o).ne'
    obtain ⟨t,h⟩ := start x
    apply assemble x t h
    rw [zero]
    have he : s o+(v o:ℝ)*x + (0:ℝ)*t = 1/2 := by dsimp [x]; field_simp; ring
    exact ⟨0,by rw [Int.cast_zero,he]; norm_num,by rw [Int.cast_zero,he]; norm_num⟩
  · let k := o.succAbove j
    have ne : v o ≠ v k := by
      intro h
      exact Fin.succAbove_ne o j (mono.injective h).symm
    have hd : (v o:ℝ)-(v k:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast ne)
    let x : ℝ := (s k-s o)/((v o:ℝ)-(v k:ℝ))
    obtain ⟨t,h⟩ := start x
    apply assemble x t h
    have hx : s o+(v o:ℝ)*x=s k+(v k:ℝ)*x := by dsimp [x]; field_simp; ring
    simpa [hx,eq,k] using h j
  · let k := o.succAbove j
    have hd : (v o:ℝ)+(v k:ℝ)≠0 := ne_of_gt (add_pos (by exact_mod_cast pos o) (by exact_mod_cast pos k))
    let x : ℝ := -(s k+s o)/((v o:ℝ)+(v k:ℝ))
    obtain ⟨t,h⟩ := start x
    apply assemble x t h
    have hx : s o+(v o:ℝ)*x= -(s k+(v k:ℝ)*x) := by dsimp [x]; field_simp; ring
    have he : s o+(v o:ℝ)*x+(w o:ℝ)*t= -(s k+(v k:ℝ)*x+(w k:ℝ)*t) := by
      rw [hx,eq]; push_cast; dsimp [k]; ring
    rw [he]
    exact safe_neg (h j)

theorem good_of_quarter_certificate (c : NearCertificate) (mono : StrictMono c.v)
    (pos : ∀ i, 0<c.v i) (den : 0<c.den)
    (near : ∀ i, 6*|(c.num:ℤ)*(c.v i:ℤ)-(c.den:ℤ)*c.u i|≤(c.den:ℤ))
    (quarter : SignedQuarter (fun j => c.projected (c.removed.succAbove j)))
    (collision : c.projected c.removed=0 ∨ ∃ j : Fin 4,
      c.projected c.removed=c.projected (c.removed.succAbove j) ∨
      c.projected c.removed= -c.projected (c.removed.succAbove j)) : Good c.v := by
  let ε : Fin 1 → ℝ := fun _ => 1/6
  apply good_of_auxiliaries (u:=fun _ : Fin 1 => c.u) (r:=1/4)
    (fun _ => (c.num:ℝ)/c.den) ε
  · intro _ i
    have hp : (0:ℝ)<c.den := by exact_mod_cast den
    have h : 6*|(c.num:ℝ)*(c.v i:ℝ)-(c.den:ℝ)*(c.u i:ℝ)|≤(c.den:ℝ) := by exact_mod_cast near i
    dsimp [ε]
    rw [show (c.num:ℝ)/c.den*(c.v i:ℝ)-(c.u i:ℝ)=
      ((c.num:ℝ)*(c.v i:ℝ)-(c.den:ℝ)*(c.u i:ℝ))/c.den by field_simp]
    rw [abs_div,abs_of_pos hp]
    apply (div_le_iff₀ hp).2
    linarith
  · norm_num [ε]
  · intro s
    obtain ⟨x,y,h⟩ := plane_quarter_of_projected (d:=c.u) mono pos c.removed c.a c.b
      quarter collision s
    exact ⟨x,fun _ => y,fun i => by simpa [mul_comm] using h i⟩

theorem signed_quarter_of_integer_template (w : Fin 4 → ℤ) (a b c d : Fin 4) (g : ℕ)
    (step turns : ℤ) (cover : ∀ i : Fin 4, i=a ∨ i=b ∨ i=c ∨ i=d)
    (gpos : 0<g) (w₁ : (w a).natAbs=g) (w₂ : (w b).natAbs=2*g) (w₃ : (w c).natAbs=3*g)
    (lo : (g:ℤ)≤4*(((w d).natAbs:ℤ)*step-(g:ℤ)*turns))
    (hi : 2*(((w d).natAbs:ℤ)*step-(g:ℤ)*turns)≤(g:ℤ)) : SignedQuarter w := by
  apply signed_quarter_of_template w a b c d g cover gpos w₁ w₂ w₃ step turns
  · have h : (g:ℝ)≤4*(((w d).natAbs:ℝ)*step-(g:ℝ)*turns) := by
      have h' := (Int.cast_le (R:=ℝ)).2 lo
      push_cast at h'
      simpa [Nat.cast_natAbs,Int.cast_abs] using h'
    have hp : 0<(g:ℝ) := by exact_mod_cast gpos
    rw [le_sub_iff_add_le]
    apply (le_div_iff₀ hp).2
    nlinarith
  · have h : 2*(((w d).natAbs:ℝ)*step-(g:ℝ)*turns)≤(g:ℝ) := by
      have h' := (Int.cast_le (R:=ℝ)).2 hi
      push_cast at h'
      simpa [Nat.cast_natAbs,Int.cast_abs] using h'
    have hp : 0<(g:ℝ) := by exact_mod_cast gpos
    rw [sub_le_iff_le_add]
    apply (div_le_iff₀ hp).2
    nlinarith

end
end Shifted
