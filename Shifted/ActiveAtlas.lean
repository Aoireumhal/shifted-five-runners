module
public import Shifted.Atlas

@[expose] public section
namespace Shifted.ActiveAtlas
open GridMachine MaskGrid

/-- Inactive slots use the universal time mask and impose no phase restrictions. -/
def activeMask (p w b : ℕ) := if w=0 then allPhases p else rowMask p w b

def times (p w : ℕ) : Array Mask := if w=0 then #[Mask.ofNat (allPhases p)] else timeTable p w

def last (p w : ℕ) : Array Mask := if w=0 then Array.replicate p (Mask.ofNat 0) else lastTable p w

def passes (p : ℕ) (v : Fin 5 → ℕ) : Bool :=
  passesTables (Mask.ofNat (rowMask p (v 0) 0)) (Mask.ofNat (allPhases p))
    (times p (v 1)) (times p (v 2)) (times p (v 3)) (last p (v 4))

theorem sound {p : ℕ} (hp : 0<p) (bound : p≤128) (v : Fin 5 → ℕ) (first : v 0=1)
    (yes : passes p v=true) : GridOn v p (fun i => v i≠0) := by
  have unit : Int.ModEq (p:ℤ) ((v 0:ℤ)*1) 1 := by rw [first];simp
  apply gridOn_of_normalized _ p 0 _ 1 unit
  intro b zero
  have hpI : 0<(p:ℤ) := by exact_mod_cast hp
  let g (i : Fin 5) := (b i%(p:ℤ)).toNat
  have asInt (i : Fin 5) : (g i:ℤ)=b i%(p:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hpI.ne')
  have lt (i : Fin 5) : g i<p := by
    have h := Int.emod_lt_of_pos (b i) hpI
    rw [← asInt i] at h
    exact_mod_cast h
  have initial : g 0=0 := by
    change (b 0)%(p:ℤ)=0%(p:ℤ) at zero
    simp [g,zero]
  let M (i : Fin 5) := Mask.ofNat (activeMask p (v i) (g i))
  have mem (i : Fin 5) : M i ∈ times p (v i) := by
    by_cases z : v i=0
    · simp [times,M,activeMask,z]
    · simp [M,activeMask,times,timeTable,z]
      exact ⟨_,row_in_table (lt i),rfl⟩
  have a1 := Array.all_eq_true_iff_forall_mem.mp yes (M 1) (mem 1)
  have a2 := Array.all_eq_true_iff_forall_mem.mp a1 (M 2) (mem 2)
  have a3 := Array.all_eq_true_iff_forall_mem.mp a2 (M 3) (mem 3)
  have live : (Mask.ofNat (allPhases p)).bit (g 4)=true := by
    rw [bit_ofNat ((lt 4).trans_le bound)]
    change (BitVec.allOnes p).getLsbD (g 4)=true
    simp [lt]
  obtain ⟨t,prep,finish⟩ := machine_clears_sound a3 live
  have tp : t.val<p := by
    by_cases z : v 4=0 <;> simpa [last,lastTable,z] using t.isLt
  have th := tp.trans_le bound
  have side : (((rowMask p (v 0) 0).testBit t.val=true ∧ (activeMask p (v 1) (g 1)).testBit t.val=true) ∧
      (activeMask p (v 2) (g 2)).testBit t.val=true) ∧ (activeMask p (v 3) (g 3)).testBit t.val=true := by
    simpa [M,bit_inter,bit_ofNat th] using prep
  have hl (z : v 4≠0) : (rowMask p (v 4) (g 4)).testBit t.val=true := by
    have f : (badPhases p (v 4) t.val).testBit (g 4)=false := by
      simpa [last,lastTable,z,bit_ofNat ((lt 4).trans_le bound)] using finish
    exact bit_rowMask.mpr ⟨tp,le_of_not_gt (fun h => Bool.noConfusion (((bit_badPhases (lt 4)).mpr h).symm.trans f))⟩
  refine ⟨(t.val:ℤ),fun i nz => ?_⟩
  have bit : (rowMask p (v i) (g i)).testBit t.val=true := by
    fin_cases i
    · simpa [initial] using side.1.1.1
    · change v 1 ≠ 0 at nz
      simpa [activeMask,nz] using side.1.1.2
    · change v 2 ≠ 0 at nz
      simpa [activeMask,nz] using side.1.2
    · change v 3 ≠ 0 at nz
      simpa [activeMask,nz] using side.2
    · exact hl nz
  have hh : (p:ℤ)≤3*(((v i:ℤ)*(t.val:ℤ)+(g i:ℤ))%(p:ℤ)) := by exact_mod_cast (bit_rowMask.mp bit).2
  rwa [asInt,Int.add_emod_emod] at hh

end Shifted.ActiveAtlas
