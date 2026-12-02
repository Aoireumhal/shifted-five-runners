module
public import Shifted.Four.QuotientVolume
public import Shifted.Plane

@[expose] public section
namespace Shifted.Four
noncomputable section
open Set Submodule Module MeasureTheory
open scoped BigOperators Pointwise

def Primitive (w : Fin 4 → ℕ) : Prop := ∀ d : ℕ,(∀ i,d∣w i) → d=1

theorem divisor_of_primitive_multiple {v : Fin 4 → ℕ} (prim : Primitive v)
    {q : ℕ} {m : ℤ} (h : ∀ i, (q:ℤ) ∣ m*(v i:ℤ)) : q ∣ m.natAbs := by
  have hg : Finset.univ.gcd v = 1 := prim _ (fun i => Finset.gcd_dvd (Finset.mem_univ i))
  have hd : q ∣ Finset.univ.gcd (fun i => m.natAbs*v i) := by
    apply Finset.dvd_gcd
    intro i _
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr (h i)
  simpa [Finset.gcd_mul_left,hg] using hd

abbrev standard : Submodule ℤ Space := span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))

def lastSpeed (v : Fin 4 → ℕ) : ℕ := v (Fin.last 3)

def ratios (v : Fin 4 → ℕ) : Space := fun i => (v i.castSucc:ℝ)/(lastSpeed v:ℝ)

/-- Projection of the four-dimensional integer lattice in the chart. -/
def lattice (v : Fin 4 → ℕ) : Submodule ℤ Space := standard ⊔ ℤ ∙ ratios v

theorem mem_standard {x : Space} : x ∈ standard ↔ ∀ i, ∃ n : ℤ, (n:ℝ)=x i := by
  simpa [Set.mem_range,standard] using (Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ x

theorem lattice_mem {v : Fin 4 → ℕ} {x : Space} : x ∈ lattice v ↔
    ∃ n : Fin 3 → ℤ, ∃ m : ℤ, ∀ i, x i=(n i:ℝ)+(m:ℝ)*ratios v i := by
  constructor
  · rintro h
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨m,rfl⟩ := Submodule.mem_span_singleton.mp hz
    choose n hn using mem_standard.mp hy
    exact ⟨n,m,fun i => by simp [hn i,zsmul_eq_mul]⟩
  · rintro ⟨n,m,h⟩
    apply Submodule.mem_sup.mpr
    refine ⟨fun i => (n i:ℝ),mem_standard.mpr (fun i => ⟨n i,rfl⟩),m • ratios v,
      Submodule.mem_span_singleton.mpr ⟨m,rfl⟩,?_⟩
    ext i
    simpa [zsmul_eq_mul] using (h i).symm

theorem discrete_lattice {v : Fin 4 → ℕ} (hq : 0<lastSpeed v) : DiscreteTopology (lattice v) := by
  let q : ℝ := lastSpeed v
  have nonzero : q≠0 := by dsimp [q];exact_mod_cast hq.ne'
  let f (x : lattice v) := q • (x.val : Space)
  have maps (x : lattice v) : f x ∈ standard := by
    obtain ⟨n,m,h⟩ := lattice_mem.mp x.property
    apply mem_standard.mpr
    intro i
    refine ⟨(lastSpeed v:ℤ)*n i + m*(v i.castSucc:ℤ),?_⟩
    change _=q*(x.val i)
    rw [h i]
    change _=q*((n i:ℝ)+(m:ℝ)*((v i.castSucc:ℝ)/q))
    push_cast
    field_simp [nonzero]
    dsimp [q]
    ring
  exact DiscreteTopology.of_continuous_injective (f:=fun x => (⟨f x,maps x⟩:standard))
    ((show Continuous f from (continuous_subtype_val.const_smul q)).subtype_mk maps)
    (fun a b h => by
      apply Subtype.ext
      apply_fun (fun z : standard => (z:Space)) at h
      change q • a.val = q • b.val at h
      exact (smul_right_injective _ nonzero) h)

theorem spans_lattice (v : Fin 4 → ℕ) [DiscreteTopology (lattice v)] : IsZLattice ℝ (lattice v) where
  span_top := by
    apply top_unique
    rw [← ZSpan.span_top (Pi.basisFun ℝ (Fin 3))]
    exact Submodule.span_mono (show (standard : Set Space) ⊆ (lattice v : Set Space) from fun _ h => Submodule.mem_sup_left h)

theorem standard_covolume : ZLattice.covolume standard volume = 1 := by
  rw [ZLattice.covolume_eq_det standard ((Pi.basisFun ℝ (Fin 3)).restrictScalars ℤ)]
  have eq : Matrix.of (((↑) : standard → Space) ∘ (Pi.basisFun ℝ (Fin 3)).restrictScalars ℤ) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp [Matrix.one_apply,Pi.single_apply,eq_comm]
  rw [eq,Matrix.det_one,abs_one]

/-- The additive order of the projected rational vector modulo the integer lattice
is exactly the last speed. Primitivity of all four coordinates is essential. -/
theorem multiple_integral_iff {v : Fin 4 → ℕ} (hq : 0<lastSpeed v) (prim : Primitive v) (m : ℤ) :
    m • ratios v ∈ standard ↔ (lastSpeed v:ℤ) ∣ m := by
  have nonzero : (lastSpeed v:ℝ)≠0 := by exact_mod_cast hq.ne'
  constructor
  · intro h
    apply Int.natCast_dvd.mpr
    apply divisor_of_primitive_multiple prim
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ⟨m,by simp [lastSpeed,mul_comm]⟩
    · obtain ⟨n,hn⟩ := mem_standard.mp h j
      simp only [Pi.smul_apply,zsmul_eq_mul,ratios] at hn
      refine ⟨n,?_⟩
      apply Int.cast_injective (α:=ℝ)
      push_cast
      field_simp [nonzero] at hn
      linarith
  · rintro ⟨d,rfl⟩
    apply mem_standard.mpr
    intro i
    refine ⟨d*(v i.castSucc:ℤ),?_⟩
    simp only [Pi.smul_apply,zsmul_eq_mul,ratios]
    push_cast
    field_simp [nonzero]

abbrev standardIn (v : Fin 4 → ℕ) : AddSubgroup (lattice v).toAddSubgroup :=
    standard.toAddSubgroup.addSubgroupOf (lattice v).toAddSubgroup

abbrev quotient (v : Fin 4 → ℕ) := (lattice v).toAddSubgroup ⧸ standardIn v

def step (v : Fin 4 → ℕ) (m : ℤ) : (lattice v).toAddSubgroup :=
  ⟨m • ratios v,Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨m,rfl⟩)⟩

def stepClass (v : Fin 4 → ℕ) (m : ℤ) : quotient v := QuotientAddGroup.mk (step v m)

theorem stepClass_eq {v : Fin 4 → ℕ} (hq : 0<lastSpeed v) (prim : Primitive v) (a b : ℤ) :
    stepClass v a = stepClass v b ↔ (lastSpeed v:ℤ) ∣ a-b := by
  rw [stepClass,stepClass,QuotientAddGroup.eq_iff_sub_mem]
  change a • ratios v - b • ratios v ∈ standard ↔ _
  rw [← sub_smul,multiple_integral_iff hq prim]

theorem relIndex_eq {v : Fin 4 → ℕ} (hq : 0<lastSpeed v) (prim : Primitive v) :
    standard.toAddSubgroup.relIndex (lattice v).toAddSubgroup = lastSpeed v := by
  let f (i : Fin (lastSpeed v)) := stepClass v (i.val:ℤ)
  have positive : 0<(lastSpeed v:ℤ) := by exact_mod_cast hq
  have inj : Function.Injective f := by
    intro i j eq
    have hd := (stepClass_eq hq prim _ _).mp eq
    have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hd)
    have ei : (i.val:ℤ)<lastSpeed v := by exact_mod_cast i.isLt
    have ej : (j.val:ℤ)<lastSpeed v := by exact_mod_cast j.isLt
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) ei,Int.emod_eq_of_lt (Int.natCast_nonneg _) ej] at h
    exact Fin.ext (by exact_mod_cast h)
  have surj : Function.Surjective f := by
    intro z
    refine QuotientAddGroup.induction_on z (fun x => ?_)
    obtain ⟨n,m,h⟩ := (lattice_mem (v:=v)).mp x.property
    have old : stepClass v m = QuotientAddGroup.mk (s:=standardIn v) x := by
      rw [stepClass,QuotientAddGroup.eq_iff_sub_mem]
      change m • ratios v - x.val ∈ standard
      refine mem_standard.mpr (fun i => ⟨-n i,?_⟩)
      simp only [Pi.sub_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, h i]
      push_cast
      ring
    let r := m%(lastSpeed v:ℤ)
    have lo : 0≤r := Int.emod_nonneg _ positive.ne'
    have upper : r<(lastSpeed v:ℤ) := Int.emod_lt_of_pos _ positive
    let i : Fin (lastSpeed v) := ⟨r.toNat,by omega⟩
    refine ⟨i,Eq.trans ?_ old⟩
    apply (stepClass_eq hq prim _ _).mpr
    change (lastSpeed v:ℤ) ∣ (r.toNat:ℤ)-m
    rw [Int.toNat_of_nonneg lo]
    exact Int.dvd_emod_sub_self
  change Nat.card (quotient v) = _
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩),Nat.card_fin]

theorem lattice_covolume {v : Fin 4 → ℕ} (hq : 0<lastSpeed v) (prim : Primitive v) :
    ZLattice.covolume (lattice v) volume = 1/(lastSpeed v:ℝ) := by
  let := discrete_lattice hq
  let := spans_lattice v
  have h := ZLattice.covolume_div_covolume_eq_relIndex standard (lattice v) (show standard ≤ lattice v from le_sup_left)
  rw [standard_covolume,relIndex_eq hq prim] at h
  have vol := ZLattice.covolume_pos (lattice v) volume
  have positive : 0<(lastSpeed v:ℝ) := by exact_mod_cast hq
  apply (eq_div_iff positive.ne').mpr
  rw [div_eq_iff vol.ne'] at h
  linarith

end
end Shifted.Four
