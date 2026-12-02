module
public import Shifted.Structure
public import Mathlib.Algebra.GCDMonoid.Finset

@[expose] public section
namespace Shifted
noncomputable section

/-- Arbitrary phases on the affine two-parameter orbit. -/
def PlaneGood (v : Fin 5 → ℕ) (d : Fin 5 → ℤ) : Prop :=
  ∀ s : Fin 5 → ℝ, ∃ x y : ℝ, ∀ i, Safe (1/5) (s i+(v i:ℝ)*x+(d i:ℝ)*y)

/-- This direct projection certificate follows from a lonely direction of the
25 vectors. Project along its perpendicular: either one zero is removed, or
one of the two equal/opposite projected speeds is removed. -/
def Compressible (v : Fin 5 → ℕ) (d : Fin 5 → ℤ) : Prop :=
  ∃ (o : Fin 5) (a b : ℤ),
    let w (i : Fin 5) := a*(v i:ℤ)+b*d i
    let u (j : Fin 4) := w (o.succAbove j)
    (∀ j, u j ≠ 0) ∧ Function.Injective (fun j => (u j).natAbs) ∧
      (w o = 0 ∨ ∃ j, w o = u j ∨ w o = -u j)

def FiveVectorCompression : Prop :=
  ∀ (v : Fin 5 → ℕ) (d : Fin 5 → ℤ), StrictMono v → (∀ i, 0 < v i) →
    (∃ i j, (v i:ℤ)*d j ≠ (v j:ℤ)*d i) → Compressible v d

theorem four_signed (four : FourSpeed) (w : Fin 4 → ℤ)
    (hi : Function.Injective (fun i => (w i).natAbs)) (hp : ∀ i, w i ≠ 0)
    (s : Fin 4 → ℝ) : ∃ t : ℝ, ∀ i, Safe (1/5) (s i+(w i:ℝ)*t) := by
  let b (i : Fin 4) := if w i < 0 then -s i else s i
  obtain ⟨t,h⟩ := four (fun i => (w i).natAbs) hi
    (fun i => Int.natAbs_pos.mpr (hp i)) b
  refine ⟨t, fun i => ?_⟩
  by_cases hn : w i < 0
  · have eq : ((w i).natAbs:ℤ) = -w i := by simp [abs_of_neg hn]
    have hr : ((w i).natAbs:ℝ) = -(w i:ℝ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z:ℝ)) eq
    simpa [b,hn,hr,add_comm] using safe_neg (h i)
  · have eq : ((w i).natAbs:ℤ) = w i := by simp [abs_of_nonneg (le_of_not_gt hn)]
    have hr : ((w i).natAbs:ℝ) = (w i:ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) eq
    simpa [b,hn,hr] using h i

/-- Choose a transverse starting point to synchronize a removed speed, then
apply the published four-speed theorem to the four surviving projections. -/
theorem plane_good_of_compression (four : FourSpeed) {v : Fin 5 → ℕ} {d : Fin 5 → ℤ}
    (mono : StrictMono v) (pos : ∀ i, 0 < v i) (cert : Compressible v d) :
    PlaneGood v d := by
  obtain ⟨o,a,b,hp,hi,case⟩ := cert
  let w (i : Fin 5) : ℤ := a*(v i:ℤ) + b*d i
  change w o = 0 ∨ ∃ j : Fin 4, w o=w (o.succAbove j) ∨ w o= -w (o.succAbove j) at case
  intro s
  have start (x : ℝ) : ∃ t : ℝ, ∀ j : Fin 4,
      Safe (1/5) (s (o.succAbove j)+(v (o.succAbove j):ℝ)*x+(w (o.succAbove j):ℝ)*t) :=
    four_signed four (fun j => w (o.succAbove j)) hi hp
      (fun j => s (o.succAbove j)+(v (o.succAbove j):ℝ)*x)
  have assemble (x t : ℝ)
      (h : ∀ j : Fin 4, Safe (1/5) (s (o.succAbove j)+(v (o.succAbove j):ℝ)*x+
        (w (o.succAbove j):ℝ)*t))
      (ho : Safe (1/5) (s o+(v o:ℝ)*x+(w o:ℝ)*t)) :
      ∃ x y : ℝ, ∀ i, Safe (1/5) (s i+(v i:ℝ)*x+(d i:ℝ)*y) := by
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

/-- Replace an integral auxiliary direction by a sufficiently close real
multiple of the speeds. The auxiliary coefficient is reduced modulo one. -/
theorem good_of_close_plane {v : Fin 5 → ℕ} {d : Fin 5 → ℤ} (plane : PlaneGood v d)
    (c : ℝ) (near : ∀ i, |c*(v i:ℝ)-(d i:ℝ)| ≤ 1/15) : Good v := by
  intro s
  obtain ⟨x,y,h⟩ := plane s
  let k := ⌊y+1/2⌋
  let z := y-(k:ℝ)
  have h₁ : (k:ℝ)≤y+1/2 := Int.floor_le _
  have h₂ : y+1/2<(k:ℝ)+1 := Int.lt_floor_add_one _
  have hz : |z| ≤ 1/2 := abs_le.mpr ⟨by dsimp [z]; linarith,by dsimp [z]; linarith⟩
  refine ⟨x+z*c,fun i => ?_⟩
  have old := safe_add_int (h i) (-(d i*k))
  obtain ⟨j,lo,up⟩ := old
  push_cast at lo up
  have err : |z*(c*(v i:ℝ)-(d i:ℝ))| ≤ (1/2)*(1/15) := by
    rw [abs_mul]
    exact mul_le_mul hz (near i) (abs_nonneg _) (by norm_num)
  have ed := abs_le.mp err
  have ident : s i+(v i:ℝ)*(x+z*c) = s i+(v i:ℝ)*x+(d i:ℝ)*y+
      -((d i:ℝ)*k)+z*(c*(v i:ℝ)-(d i:ℝ)) := by dsimp [z]; ring
  rw [ident]
  exact ⟨j,by linarith [ed.1],by linarith [ed.2]⟩

/-- A common divisor of all m*vᵢ divides m for a primitive integral vector. -/
theorem divisor_of_primitive_multiple {v : Fin 5 → ℕ} (prim : Primitive v)
    {q : ℕ} {m : ℤ} (h : ∀ i, (q:ℤ) ∣ m*(v i:ℤ)) : q ∣ m.natAbs := by
  have hg : Finset.univ.gcd v = 1 := prim _ (fun i => Finset.gcd_dvd (Finset.mem_univ i))
  have hd : q ∣ Finset.univ.gcd (fun i => m.natAbs*v i) := by
    apply Finset.dvd_gcd
    intro i _
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr (h i)
  simpa [Finset.gcd_mul_left,hg] using hd

/-- Independent explicit height proof. The only external mathematical inputs
are the established four-speed theorem and the five-vector projection
certificate. The latter follows from the rational LVP computation. -/
theorem good_of_large_last (four : FourSpeed) (five : FiveVectorCompression)
    {v : Fin 5 → ℕ} (mono : StrictMono v) (pos : ∀ i, 0<v i) (prim : Primitive v)
    (large : 50625 < v (Fin.last 4)) : Good v := by
  let q := v (Fin.last 4)
  let a (i : Fin 4) := v i.castSucc
  obtain ⟨m,hm,bound,w,d,hr⟩ := small_four_residues q (pos _) a
  let u : Fin 5 → ℤ := Fin.lastCases m d
  have ul : u (Fin.last 4) = m := Fin.lastCases_last
  have ui (i : Fin 4) : u i.castSucc = d i := Fin.lastCases_castSucc i
  have nonparallel : ∃ i j, (v i:ℤ)*u j ≠ (v j:ℤ)*u i := by
    by_contra! h
    have div (i : Fin 5) : (q:ℤ) ∣ m*(v i:ℤ) := by
      have eq := h i (Fin.last 4)
      rw [ul] at eq
      exact ⟨u i,by simpa only [q,mul_comm m] using eq⟩
    have result := divisor_of_primitive_multiple prim div
    have nq := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) result
    have b' : m.natAbs ≤ 50625 := by
      rw [Int.abs_eq_natAbs] at bound
      exact_mod_cast bound
    omega
  apply good_of_close_plane (plane_good_of_compression four mono pos
    (five v u mono pos nonparallel)) ((m:ℝ)/(q:ℝ))
  have hq : (0:ℝ)<q := by exact_mod_cast pos (Fin.last 4)
  intro i
  induction i using Fin.lastCases with
  | last =>
    rw [ul]
    change |(m:ℝ)/(q:ℝ)*q-(m:ℝ)| ≤ 1/15
    rw [div_mul_cancel₀ _ hq.ne',sub_self,abs_zero]
    norm_num
  | cast i =>
    rw [ui]
    have eq : (m:ℝ)*(v i.castSucc:ℝ)=(w i:ℝ)+(q:ℝ)*(d i:ℝ) := by
      exact_mod_cast (hr i).1
    have width : 15*|(w i:ℝ)| < (q:ℝ) := by
      exact_mod_cast (hr i).2
    have identity : (m:ℝ)/q*(v i.castSucc:ℝ)-(d i:ℝ)=(w i:ℝ)/q := by
      field_simp
      linear_combination eq
    rw [identity,abs_div,abs_of_pos hq]
    apply (div_le_iff₀ hq).2
    linarith

/-- Exactly 5 + 10 + 10 events. Ordering prevents the double-counting
of the two orientations of a pair. -/
inductive RootLabel where
  | single (i : Fin 5)
  | plus (i j : Fin 5) (h : i<j)
  | minus (i j : Fin 5) (h : i<j)

def RootLabel.eval (w : Fin 5 → ℤ) : RootLabel → ℤ
  | .single i => w i
  | .plus i j _ => w i + w j
  | .minus i j _ => w i - w j

def RootLabel.touches (o : Fin 5) : RootLabel → Prop
  | .single i => i=o
  | .plus i j _ => i=o ∨ j=o
  | .minus i j _ => i=o ∨ j=o

/-- LVP for the integral planar columns (vᵢ,dᵢ), encoded by an integral
normal annihilating exactly one of the 25 labelled nonzero vectors. -/
def FiveVectorLonely : Prop :=
  ∀ (v : Fin 5 → ℕ) (d : Fin 5 → ℤ), StrictMono v → (∀ i, 0 < v i) →
    (∃ i j, (v i:ℤ)*d j ≠ (v j:ℤ)*d i) → ∃ (a b : ℤ),
    ∃! r : RootLabel, r.eval (fun i => a*(v i:ℤ)+b*d i) = 0

private theorem excluding_touch {w : Fin 5 → ℤ} {o : Fin 5} {r : RootLabel}
    (touch : r.touches o) (only : ∀ r', r'.eval w = 0 → r'=r) :
    (∀ j : Fin 4, w (o.succAbove j) ≠ 0) ∧
    Function.Injective (fun j : Fin 4 => (w (o.succAbove j)).natAbs) := by
  have forbid (c : RootLabel) (hc : ¬ c.touches o) : c.eval w ≠ 0 := by
    intro zero
    exact hc (only c zero ▸ touch)
  constructor
  · exact fun j => forbid (.single _) (Fin.succAbove_ne _ j)
  · intro j k eq
    by_contra ne
    let x := o.succAbove j
    let y := o.succAbove k
    have xy : x ≠ y := fun h => ne (Fin.succAbove_right_injective h)
    have xa : x ≠ o := Fin.succAbove_ne _ _
    have ya : y ≠ o := Fin.succAbove_ne _ _
    have absolute : |w x|=|w y| := by simpa [x,y] using congrArg (fun n : ℕ => (n:ℤ)) eq
    rcases lt_or_gt_of_ne xy with lt|gt
    · rcases abs_eq_abs.mp absolute with same|opposite
      · exact forbid (.minus x y lt) (not_or.mpr ⟨xa,ya⟩) (sub_eq_zero.mpr same)
      · exact forbid (.plus x y lt) (not_or.mpr ⟨xa,ya⟩) (by simp [RootLabel.eval,opposite])
    · rcases abs_eq_abs.mp absolute with same|opposite
      · exact forbid (.minus y x gt) (not_or.mpr ⟨ya,xa⟩) (sub_eq_zero.mpr same.symm)
      · exact forbid (.plus y x gt) (not_or.mpr ⟨ya,xa⟩) (by simp [RootLabel.eval,opposite])

theorem compression_of_lonely (lvp : FiveVectorLonely) : FiveVectorCompression := by
  intro v d mono pos nonparallel
  obtain ⟨a,b,r,ev,only⟩ := lvp v d mono pos nonparallel
  let w (i : Fin 5) := a*(v i:ℤ)+b*d i
  change r.eval w = 0 at ev
  cases r with
  | single i =>
    obtain ⟨hp,hi⟩ := excluding_touch (o:=i) (r:=.single i) rfl only
    exact ⟨i,a,b,hp,hi,Or.inl ev⟩
  | plus i k ik =>
    obtain ⟨hp,hi⟩ := excluding_touch (o:=i) (r:=.plus i k ik) (Or.inl rfl) only
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (ne_of_gt ik)
    refine ⟨i,a,b,hp,hi,Or.inr ⟨j,Or.inr ?_⟩⟩
    change w i= -w (i.succAbove j)
    rw [hj]
    exact eq_neg_of_add_eq_zero_left ev
  | minus i k ik =>
    obtain ⟨hp,hi⟩ := excluding_touch (o:=i) (r:=.minus i k ik) (Or.inl rfl) only
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (ne_of_gt ik)
    refine ⟨i,a,b,hp,hi,Or.inr ⟨j,Or.inl ?_⟩⟩
    change w i=w (i.succAbove j)
    rw [hj]
    exact sub_eq_zero.mp ev

theorem good_of_large_last_lvp (four : FourSpeed) (lvp : FiveVectorLonely)
    {v : Fin 5 → ℕ} (mono : StrictMono v) (pos : ∀ i, 0<v i) (prim : Primitive v)
    (large : 50625 < v (Fin.last 4)) : Good v :=
  good_of_large_last four (compression_of_lonely lvp) mono pos prim large

end
end Shifted
