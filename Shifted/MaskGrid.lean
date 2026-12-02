module
public import Shifted.Residues

@[expose] public section
namespace Shifted.MaskGrid

/-- Bit k stores the admissibility of the actual discrete time k. -/
def rowMask (p w b : ℕ) : ℕ :=
  (BitVec.ofBoolListLE ((List.range p).map (fun k => decide (p≤3*((w*k+b)%p))))).toNat

def table (p w : ℕ) : List ℕ := (List.range p).map (rowMask p w)

theorem bit_rowMask {p w b k : ℕ} : (rowMask p w b).testBit k = true ↔
    k<p ∧ p≤3*((w*k+b)%p) := by
  change (BitVec.ofBoolListLE _).getLsbD k = true ↔ _
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  by_cases h : k<p
  · simp [h]
  · simp [h]

theorem row_in_table {p w b : ℕ} (h : b<p) : rowMask p w b ∈ table p w :=
  List.mem_map.mpr ⟨b,List.mem_range.mpr h,rfl⟩

/-- Universal enumeration with the first phase fixed at zero, using bounded
natural-number bit intersections. -/
def passes (p : ℕ) (v : Fin 5 → ℕ) : Bool :=
  let first := rowMask p (v 0) 0
  (table p (v 1)).all (fun a => (table p (v 2)).all (fun b =>
    (table p (v 3)).all (fun c => (table p (v 4)).all (fun d => (first &&& a &&& b &&& c &&& d) != 0))))

theorem sound_normalized {v : Fin 5 → ℕ} {p : ℕ} (hp : 0<p) (check : passes p v=true)
    (b : Fin 5 → ℤ) (zero : Int.ModEq (p:ℤ) (b 0) 0) :
    ∃ k : ℤ, ∀ i, (p:ℤ)≤3*(((v i:ℤ)*k+b i)%(p:ℤ)) := by
  have hpi : 0<(p:ℤ) := by exact_mod_cast hp
  let g (i : Fin 5) := (b i%(p:ℤ)).toNat
  have asInt (i : Fin 5) : (g i:ℤ)=b i%(p:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hpi.ne')
  have lt (i : Fin 5) : g i<p := by
    have h := Int.emod_lt_of_pos (b i) hpi
    rw [← asInt i] at h
    exact_mod_cast h
  have first : g 0=0 := by
    change (b 0)%(p:ℤ)=0%(p:ℤ) at zero
    simp [g,zero]
  let M (i : Fin 5) := rowMask p (v i) (g i)
  have mem (i) : M i ∈ table p (v i) := row_in_table (lt i)
  have h1 := List.all_eq_true.mp check (M 1) (mem 1)
  have h2 := List.all_eq_true.mp h1 (M 2) (mem 2)
  have h3 := List.all_eq_true.mp h2 (M 3) (mem 3)
  have h4 := List.all_eq_true.mp h3 (M 4) (mem 4)
  let mask := M 0 &&& M 1 &&& M 2 &&& M 3 &&& M 4
  have nz : mask ≠ 0 := by simpa [mask,M,first] using h4
  let k := mask.log2
  have bit : mask.testBit k = true := Nat.testBit_log2 nz
  simp only [mask,Nat.testBit_and,Bool.and_eq_true] at bit
  have each (i : Fin 5) : (M i).testBit k=true := by
    fin_cases i
    · exact bit.1.1.1.1
    · exact bit.1.1.1.2
    · exact bit.1.1.2
    · exact bit.1.2
    · exact bit.2
  refine ⟨(k:ℤ),fun i => ?_⟩
  have h := (bit_rowMask.mp (each i)).2
  have z : (p:ℤ)≤3*(((v i:ℤ)*(k:ℤ)+(g i:ℤ))%(p:ℤ)) := by exact_mod_cast h
  rwa [asInt, Int.add_emod_emod] at z

theorem good_of_passes {v : Fin 5 → ℕ} {p : ℕ} (hp : 0<p) (m : ℤ)
    (unit : Int.ModEq (p:ℤ) ((v 0:ℤ)*m) 1) (check : passes p v=true) : Good v := by
  apply good_of_modular_grid hp
  have grid : GridOn v p (fun _ => True) := gridOn_of_normalized v p 0 _ m unit (fun b z => by
    obtain ⟨k,hk⟩ := sound_normalized hp check b z
    exact ⟨k,fun i _ => hk i⟩)
  exact fun b => (grid b).imp (fun k h i => h i trivial)

end Shifted.MaskGrid
