module
public import Shifted.Vendor.Minkowski.MinkowskiSecond
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Shifted.Chart
noncomputable section
open MeasureTheory Set Matrix
open scoped Matrix BigOperators ENNReal

abbrev Space := Fin 4 → ℝ

/-- Affine coordinates on the real quotient along the line (w,1). -/
def project (w x : Space) (t : ℝ) : Space := fun i => x i - w i*t

/-- Image of the five-dimensional cube [0,2]^5. -/
def positiveBody (w : Space) : Set Space :=
  {y | ∃ x : Space, ∃ t : ℝ, (∀ i, x i ∈ Icc 0 2) ∧ t ∈ Icc 0 2 ∧ project w x t = y}

def openBox : Set Space := Set.pi univ (fun _ => Ioo 0 2)

/-- Delete a generator. Deleting the last gives identity. Deleting any other puts
the last generator in its column, avoiding a permutation of the domain. -/
def faceMatrix (w : Space) : Option (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ
  | none => 1
  | some k => (1 : Matrix (Fin 4) (Fin 4) ℝ).updateCol k (fun j => -w j)

theorem face_det (w : Space) (k : Fin 4) : (faceMatrix w (some k)).det = -w k := by
  have h := Matrix.det_updateCol_sum (1 : Matrix (Fin 4) (Fin 4) ℝ) k (-w)
  simpa [faceMatrix,Matrix.one_apply] using h

theorem face_apply (w x : Space) (k i : Fin 4) :
    (faceMatrix w (some k)).toLin' x i = (if i=k then 0 else x i) - w i*x k := by
  rw [Matrix.toLin'_apply]
  change (∑ j : Fin 4, faceMatrix w (some k) i j * x j) = _
  fin_cases k <;> fin_cases i <;>
    simp [Fin.sum_univ_succ,faceMatrix,Matrix.updateCol_apply, Matrix.one_apply] <;> ring

def cell (w : Space) (k : Option (Fin 4)) : Set Space := (faceMatrix w k).toLin' '' openBox

def slope (w y : Space) : Option (Fin 4) → ℝ
  | none => 0
  | some i => y i/w i

theorem cell_minimal {w : Space} (hw : ∀ i, 0<w i) {k : Option (Fin 4)}
    {y : Space} (hy : y ∈ cell w k) (j : Option (Fin 4)) (ne : j≠k) :
    slope w y k < slope w y j := by
  obtain ⟨x,hx,rfl⟩ := hy
  have pos (i) : 0<x i := (hx i (Set.mem_univ i)).1
  cases k with
  | none =>
    cases j with
    | none => exact False.elim (ne rfl)
    | some i => simpa [slope,faceMatrix] using div_pos (pos i) (hw i)
  | some k =>
    have fixed : slope w ((faceMatrix w (some k)).toLin' x) (some k) = -x k := by
      simp [slope,face_apply]
      field_simp [(hw k).ne']
    rw [fixed]
    cases j with
    | none => simpa [slope] using pos k
    | some i =>
      have neq : i≠k := fun h => ne (congrArg some h)
      rw [slope,face_apply,ite_eq_right neq,lt_div_iff₀ (hw i)]
      linarith [pos i]

theorem cells_disjoint {w : Space} (hw : ∀ i, 0<w i) : Pairwise (fun i j => Disjoint (cell w i) (cell w j)) := by
  intro i j h
  apply Set.disjoint_left.mpr
  intro y hi hj
  exact (cell_minimal hw hi j h.symm).asymm (cell_minimal hw hj i h)

theorem cell_subset (w : Space) (k : Option (Fin 4)) : cell w k ⊆ positiveBody w := by
  rintro _ ⟨x,hx,rfl⟩
  have inside (i) : x i ∈ Icc (0:ℝ) 2 := Ioo_subset_Icc_self (hx i (Set.mem_univ i))
  cases k with
  | none =>
    refine ⟨x,0,inside,by norm_num,?_⟩
    ext i
    simp [project,faceMatrix]
  | some k =>
    refine ⟨(fun i => if i=k then 0 else x i),x k,?_,inside k,?_⟩
    · intro i
      by_cases h : i=k <;> simp [h,inside i]
    · ext i
      simp only [project,face_apply]

theorem isOpen_cell {w : Space} (hw : ∀ i, 0<w i) (k : Option (Fin 4)) : IsOpen (cell w k) := by
  have nonzero : LinearMap.det (faceMatrix w k).toLin' ≠ 0 := by
    rw [LinearMap.det_toLin']
    cases k with
    | none => simp [faceMatrix]
    | some k => rw [face_det]; exact neg_ne_zero.mpr (hw k).ne'
  let e := ((faceMatrix w k).toLin'.equivOfDetNeZero nonzero).toContinuousLinearEquiv
  exact e.isOpenMap _ (isOpen_set_pi (Set.toFinite _) (fun _ _ => isOpen_Ioo))

theorem volume_openBox : volume openBox = 16 := by
  rw [openBox,Real.volume_pi_Ioo (a:=fun _ : Fin 4 => 0) (b:=fun _ => 2)]
  norm_num

theorem volume_cell (w : Space) (k : Option (Fin 4)) :
    volume (cell w k) = ENNReal.ofReal |(faceMatrix w k).det| * 16 := by
  rw [cell, Measure.addHaar_image_linearMap,LinearMap.det_toLin',volume_openBox]

theorem volume_positiveBody_lower {w : Space} (hw : ∀ i, 0<w i) :
    ENNReal.ofReal (16*(1+∑ i, w i)) ≤ volume (positiveBody w) := by
  have subset : (⋃ k, cell w k) ⊆ positiveBody w := Set.iUnion_subset (cell_subset w)
  have eq := measure_iUnion (μ:=volume) (cells_disjoint hw) (fun k => (isOpen_cell hw k).measurableSet)
  rw [tsum_fintype,Fintype.sum_option] at eq
  simp only [volume_cell,face_det,abs_neg,abs_of_pos (hw _)] at eq
  have one : (faceMatrix w none).det=1 := by simp [faceMatrix]
  rw [one,abs_one,ENNReal.ofReal_one,one_mul,← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hw i).le)] at eq
  have bound := measure_mono (μ:=volume) subset
  rw [eq] at bound
  convert bound using 1
  rw [mul_add, mul_one,ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => (hw i).le)),
    ENNReal.ofReal_mul (by norm_num)]
  norm_num [mul_comm]

/-- Image of [-1,1]^5, the symmetric convex body to which successive minima apply. -/
def body (w : Space) : Set Space :=
  {y | ∃ x : Space, ∃ t : ℝ, (∀ i, |x i| ≤ 1) ∧ |t|≤1 ∧ project w x t = y}

theorem volume_centered_eq (w : Space) : volume (body w) = volume (positiveBody w) := by
  let c : Space := fun i => w i-1
  have eq : body w = (fun y => c+y) '' positiveBody w := by
    ext y
    constructor
    · rintro ⟨x,t,hx,ht,rfl⟩
      refine ⟨project w (fun i => x i+1) (t+1),?_,?_⟩
      · refine ⟨fun i => x i+1,t+1,?_,?_,rfl⟩
        · intro i
          have h := abs_le.mp (hx i)
          exact ⟨by linarith [h.1],by linarith [h.2]⟩
        · have h := abs_le.mp ht
          exact ⟨by linarith [h.1],by linarith [h.2]⟩
      · ext i
        dsimp [project,c];ring
    · rintro ⟨z,⟨x,t,hx,ht,rfl⟩,rfl⟩
      refine ⟨fun i => x i-1,t-1,?_,?_,?_⟩
      · intro i
        exact abs_le.mpr ⟨by linarith [(hx i).1],by linarith [(hx i).2]⟩
      · exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
      · ext i
        dsimp [project,c];ring
  rw [eq,Set.image_add_left,measure_preimage_add]

theorem volume_body_lower {w : Space} (hw : ∀ i, 0<w i) :
    ENNReal.ofReal (16*(1+∑ i, w i)) ≤ volume (body w) := by
  rw [volume_centered_eq]
  exact volume_positiveBody_lower hw

def projLinear (w : Space) : (Space × ℝ) →ₗ[ℝ] Space where
  toFun z := project w z.1 z.2
  map_add' x y := by ext i; dsimp [project]; ring
  map_smul' r x := by ext i; dsimp [project]; ring

def cube : Set (Space × ℝ) := (Icc (-1) 1 : Set Space) ×ˢ (Icc (-1) 1 : Set ℝ)

theorem body_eq_image (w : Space) : body w = projLinear w '' cube := by
  ext y
  constructor
  · rintro ⟨x,t,hx,ht,rfl⟩
    exact ⟨(x,t),⟨⟨fun i => (abs_le.mp (hx i)).1,fun i => (abs_le.mp (hx i)).2⟩,abs_le.mp ht⟩,rfl⟩
  · rintro ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    exact ⟨x,t,fun i => abs_le.mpr ⟨hx.1 i,hx.2 i⟩,abs_le.mpr ht,rfl⟩

theorem compact_body (w : Space) : IsCompact (body w) := by
  rw [body_eq_image]
  exact (isCompact_Icc.prod isCompact_Icc).image (projLinear w).continuous_of_finiteDimensional

theorem convex_body (w : Space) : Convex ℝ (body w) := by
  rw [body_eq_image]
  exact ((convex_Icc _ _).prod (convex_Icc _ _)).linear_image _

theorem symmetric_body (w : Space) : ∀ y ∈ body w, -y ∈ body w := by
  rintro y ⟨x,t,hx,ht,rfl⟩
  refine ⟨-x,-t,fun i => by simpa using hx i,by simpa using ht,?_⟩
  ext i
  dsimp [project];ring

theorem interior_body (w : Space) : (interior (body w)).Nonempty := by
  let U : Set Space := Set.pi univ (fun _ => Ioo (-1:ℝ) 1)
  have Uopen : IsOpen U := isOpen_set_pi (Set.toFinite _) (fun _ _ => isOpen_Ioo)
  have inside : U ⊆ body w := by
    intro y hy
    refine ⟨y,0,fun i => abs_le.mpr (Ioo_subset_Icc_self (hy i (Set.mem_univ i))),by norm_num,?_⟩
    ext i
    simp [project]
  exact ⟨0,Uopen.subset_interior_iff.mpr inside (by intro i _; norm_num)⟩

/-- Minkowski's upper product specialized to the actual projected body, with
only the projected lattice covolume left symbolic. -/
theorem minkowski_for_body {w : Space} (hw : ∀ i, 0<w i) (L : Submodule ℤ Space)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    (∏ i : Fin 4, ZLattice.successiveMinimum L (body w) i) * (1+∑ i,w i)
      ≤ ZLattice.covolume L volume := by
  have dim : Module.finrank ℝ Space = 4 := by simp [Space]
  have bound := ZLattice.prod_successiveMinimum_mul_measure_le L volume
    (convex_body w) (symmetric_body w) (interior_body w) (compact_body w).isBounded
  rw [dim,← Fin.prod_univ_eq_prod_range] at bound
  have nonneg : 0 ≤ ∏ i : Fin 4, ZLattice.successiveMinimum L (body w) i := by
    apply Finset.prod_nonneg
    intro i _
    exact (ZLattice.successiveMinimum_pos L (convex_body w) (symmetric_body w) (interior_body w)
      (compact_body w).isBounded (dim.symm ▸ i.isLt)).le
  have sz : 0≤16*(1+∑ i,w i) := mul_nonneg (by norm_num) (by
    have := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => (hw i).le);linarith)
  have vol : 16*(1+∑ i,w i) ≤ (volume (body w)).toReal := by
    have lower := ENNReal.toReal_mono (compact_body w).measure_lt_top.ne (volume_body_lower hw)
    rwa [ENNReal.toReal_ofReal sz] at lower
  have both := (mul_le_mul_of_nonneg_left vol nonneg).trans bound
  linarith only [both]

end
end Shifted.Chart
