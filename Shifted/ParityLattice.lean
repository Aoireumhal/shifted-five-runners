module
public import Shifted.Flags

@[expose] public section
namespace Shifted.Chart
noncomputable section
open Set Submodule Module
open scoped BigOperators

abbrev Ambient := Fin 5 → ℝ
abbrev standardFive : Submodule ℤ Ambient := span ℤ (Set.range (Pi.basisFun ℝ (Fin 5)))

theorem mem_standardFive {x : Ambient} : x∈standardFive ↔ ∀ i, ∃ z : ℤ, (z:ℝ)=x i := by
  simpa [Set.mem_range,standardFive] using (Pi.basisFun ℝ (Fin 5)).mem_span_iff_repr_mem ℤ x

def rowSpace (A : Matrix (Fin 3) (Fin 5) ℤ) : Submodule ℝ Ambient :=
  span ℝ (Set.range (fun j => castRow (A j)))

def saturated (W : Submodule ℝ Ambient) : Submodule ℤ W := ZLattice.comap ℝ standardFive W.subtype

instance (W : Submodule ℝ Ambient) : DiscreteTopology (saturated W) :=
  ZLattice.comap_discreteTopology ℝ standardFive W.subtypeL.continuous W.subtype_injective

theorem spans_saturated (A : Matrix (Fin 3) (Fin 5) ℤ) : IsZLattice ℝ (saturated (rowSpace A)) where
  span_top := by
    let W := rowSpace A
    let R (k : Fin 3) : W := ⟨castRow (A k),Submodule.subset_span ⟨k,rfl⟩⟩
    have integral (k) : R k ∈ saturated W := mem_standardFive.mpr (fun i => ⟨A k i,rfl⟩)
    apply top_unique
    intro x _
    obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp x.property
    have sum : ∑ k, c k • R k = x := by
      apply Subtype.ext
      simpa [R,Submodule.coe_sum] using eq
    rw [← sum]
    exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (integral k)))

def bitZ (b : Bool) : ℤ := if b then 1 else 0

/-- No nonzero binary linear combination of the three rows vanishes modulo 2. -/
def IndependentModTwo (B : Matrix (Fin 3) (Fin 5) ℤ) : Prop :=
  ∀ a : Fin 3 → Bool, (∀ i, Even (∑ j, bitZ (a j)*B j i)) → ∀ j, a j=false

/-- A basis of the saturated row lattice gives actual integer half-translations
in the orbit whose reduction modulo two has full binary rank. -/
theorem saturated_rows (A : Matrix (Fin 3) (Fin 5) ℤ)
    (ind : LinearIndependent ℝ (fun j => castRow (A j))) :
    ∃ B : Matrix (Fin 3) (Fin 5) ℤ, (∀ j,castRow (B j)∈rowSpace A) ∧
      LinearIndependent ℝ (fun j => castRow (B j)) ∧ IndependentModTwo B := by
  let W := rowSpace A
  let L := saturated W
  let := spans_saturated A
  let := ZLattice.module_free ℝ L
  let := ZLattice.module_finite ℝ L
  have card : Fintype.card (Module.Free.ChooseBasisIndex ℤ L)=3 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex,ZLattice.rank ℝ L]
    exact (finrank_span_eq_card ind).trans (by simp)
  let basis : Basis (Fin 3) ℤ L := (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivFinOfCardEq card)
  choose B vals using fun j : Fin 3 => mem_standardFive.mp (show ((basis j).val:Ambient)∈standardFive from (basis j).property)
  have value (j) : castRow (B j)=((basis j).val:Ambient) := funext (vals j)
  refine ⟨Matrix.of B,fun j => ?_,?_,?_⟩
  · change castRow (B j) ∈ W
    rw [value];exact (basis j).val.property
  · let br := basis.ofZLatticeBasis ℝ L
    have mapped := br.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)
    have same (j) : W.subtype (br j) = castRow (B j) := by
      rw [value]
      exact congrArg Subtype.val (basis.ofZLatticeBasis_apply ℝ L j)
    change LinearIndependent ℝ (fun j => castRow (B j))
    rw [← show W.subtype ∘ br = (fun j => castRow (B j)) from funext same]
    exact mapped
  · intro a even j
    let x : L := ∑ k, bitZ (a k) • basis k
    let half : W := (1/2:ℝ) • x.val
    have x_coord (i : Fin 5) : (x.val:Ambient) i = ∑ k, (bitZ (a k):ℝ)*(B k i:ℝ) := by
      dsimp [x]
      simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,zsmul_eq_mul,Pi.mul_apply,Pi.intCast_apply,vals]
    have integral : half ∈ L := by
      apply mem_standardFive.mpr
      intro i
      obtain ⟨z,hz⟩ := even i
      refine ⟨z,?_⟩
      change (z:ℝ)=(1/2:ℝ)*(x.val:Ambient) i
      rw [x_coord]
      have hr := congrArg (fun z : ℤ => (z:ℝ)) hz
      push_cast at hr
      change (∑ k, (bitZ (a k):ℝ)*(B k i:ℝ)) = _ at hr
      linarith
    let y : L := ⟨half,integral⟩
    have eq : x = (2:ℤ) • y := by
      apply Subtype.ext
      change x.val = (2:ℤ) • ((1/2:ℝ) • x.val)
      module
    let l := basis.coord j
    have self (k) : l (basis k) = if k=j then 1 else 0 := basis.repr_self_apply k j
    have ev := congrArg l eq
    change l (∑ k, bitZ (a k) • basis k) = l ((2:ℤ) • y) at ev
    simp only [map_sum,map_smul,self,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at ev
    cases h : a j with
    | false => rfl
    | true =>
      rw [h] at ev
      simp only [bitZ,ite_true] at ev
      omega

end
end Shifted.Chart
