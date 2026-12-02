module
public import Shifted.RegistryData
public import Shifted.Residual
public import Shifted.LowNear
public import Shifted.PhaseCover.FiveCases
public import Std.Data.HashSet.Lemmas
public meta import Shifted.RegistryData
public meta import Shifted.Residual
public meta import Shifted.LowNear
public meta import Shifted.PhaseCover.FiveCases

@[expose] public section
namespace Shifted.Registry

def pack (v : Fin 5 → ℕ) := encode (v 0) (v 1) (v 2) (v 3) (v 4)

def cases : List (Fin 5 → ℕ) := canonical :: ((Residual.rows ++ LowNear.rows).map NearCertificate.v ++ PhaseCover.Five.examples)

def provenKeys : Std.HashSet ℕ := Std.HashSet.ofList (cases.filterMap fun v =>
  if (List.finRange 5).all (fun i => decide (v i<4096)) then some (pack v) else none)

theorem verified : keys.all (fun k => provenKeys.contains k)=true := by native_decide

theorem pack_injective {v w : Fin 5 → ℕ} (hv : ∀i,v i<4096) (hw : ∀i,w i<4096) (h : pack v=pack w) : v=w := by
  have unpack (u : Fin 5 → ℕ) (small : ∀i,u i<4096) (i : Fin 5) : pack u/4096^i.val%4096=u i := by
    have := small 0;have := small 1;have := small 2;have := small 3;have := small 4
    fin_cases i <;> simp [pack,encode] <;> omega
  funext i
  rw [← unpack v hv i, h, unpack w hw i]

theorem gcd_one {v : Fin 5 → ℕ} (prim : Primitive v) : (((((v 0).gcd (v 1)).gcd (v 2)).gcd (v 3)).gcd (v 4))=1 := by
  let a := (v 0).gcd (v 1)
  let b := a.gcd (v 2)
  let c := b.gcd (v 3)
  let d := c.gcd (v 4)
  have dc : d∣c := Nat.gcd_dvd_left _ _
  have db : d∣b := dc.trans (Nat.gcd_dvd_left _ _)
  have da : d∣a := db.trans (Nat.gcd_dvd_left _ _)
  apply prim d
  intro i
  fin_cases i
  · exact da.trans (Nat.gcd_dvd_left _ _)
  · exact da.trans (Nat.gcd_dvd_right _ _)
  · exact db.trans (Nat.gcd_dvd_right _ _)
  · exact dc.trans (Nat.gcd_dvd_right _ _)
  · exact Nat.gcd_dvd_right _ _

theorem sound (four : FourSpeed) {v : Fin 5 → ℕ} (mono : StrictMono v) (pos : ∀ i,0<v i)
    (prim : Primitive v) (small : ∀ i,v i<4096) (yes : accept (v 0) (v 1) (v 2) (v 3) (v 4)=true) :
    v=canonical ∨ Good v := by
  have mem : pack v∈keys := by simpa [accept,gcd_one prim,index,pack] using yes
  have found : pack v∈provenKeys := List.all_eq_true.mp verified _ mem
  have parsed : ∃ w∈cases, (∀ i,w i<4096) ∧ pack w=pack v := by simpa [provenKeys] using found
  obtain ⟨w,h,bd,eq⟩ := parsed
  obtain rfl := pack_injective bd small eq
  rcases List.mem_cons.mp h with canon|other
  · exact Or.inl canon
  right
  rcases List.mem_append.mp other with near|exactCase
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp near
    rcases List.mem_append.mp hc with high|low
    · exact Residual.all_good four high mono pos
    · exact LowNear.all_good four low mono pos
  · exact PhaseCover.Five.every_example exactCase

end Shifted.Registry
