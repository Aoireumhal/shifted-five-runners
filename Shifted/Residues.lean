module
public import Shifted.Coverage
public import Mathlib.Data.Int.ModEq

@[expose] public section
namespace Shifted

/-- A concrete finite modular statement, including arbitrary discrete phases.
Converting signed real-lift phase floors to this domain loses no cases. -/
def FiniteGrid {ι : Type*} (v : ι → ℕ) (p : ℕ) (selected : ι → Prop) : Prop :=
  ∀ b : ι → Fin p, ∃ k : Fin p, ∀ i, selected i →
    p ≤ 3*((v i*k.val+(b i).val)%p)

theorem gridOn_of_finite {ι : Type*} (v : ι → ℕ) {p : ℕ} (hp : 0<p)
    (selected : ι → Prop) (grid : FiniteGrid v p selected) : GridOn v p selected := by
  intro b
  have hpi : (0:ℤ)<p := by exact_mod_cast hp
  have low (i) : 0≤b i%(p:ℤ) := Int.emod_nonneg _ hpi.ne'
  let g (i : ι) : Fin p := ⟨(b i%(p:ℤ)).toNat,by
    have h := Int.emod_lt_of_pos (b i) hpi
    exact_mod_cast (show (((b i%(p:ℤ)).toNat:ℤ))<(p:ℤ) by rwa [Int.toNat_of_nonneg (low i)])⟩
  obtain ⟨k,hk⟩ := grid g
  refine ⟨(k.val:ℤ),fun i sel => ?_⟩
  have h : (p:ℤ)≤3*((((v i:ℤ)*k.val)+(g i).val)%(p:ℤ)) := by exact_mod_cast hk i sel
  have same : ((g i).val:ℤ) = b i%(p:ℤ) := Int.toNat_of_nonneg (low i)
  rw [same,Int.add_emod_emod] at h
  exact h

/-- Coordinatewise congruent positive speeds have the same finite test. -/
theorem finiteGrid_congr {ι : Type*} {p : ℕ} {v w : ι → ℕ} (selected : ι → Prop)
    (same : ∀ i, selected i → v i%p=w i%p) (grid : FiniteGrid w p selected) :
    FiniteGrid v p selected := by
  intro b
  obtain ⟨k,h⟩ := grid b
  refine ⟨k,fun i hi => ?_⟩
  have eq : (v i*k.val+(b i).val)%p=(w i*k.val+(b i).val)%p := by
    rw [Nat.add_mod (v i*k.val) (b i).val p,Nat.add_mod (w i*k.val) (b i).val p,
      Nat.mul_mod (v i) k.val p,Nat.mul_mod (w i) k.val p,same i hi]
  rw [eq]
  exact h i hi

/-- Reflection about the middle of the forbidden residue segment preserves
whether a residue is good. The lemma covers composite as well as prime moduli. -/
theorem reflected_residue {p : ℤ} (hp : 0<p) (x : ℤ) :
    p≤3*((((p+2)/3)-1-x)%p) ↔ p≤3*(x%p) := by
  let L := (p+2)/3
  let r := x%p
  have low : 0≤r := Int.emod_nonneg _ hp.ne'
  have high : r<p := Int.emod_lt_of_pos _ hp
  have lpos : 0<L := by dsimp [L]; omega
  have lsmall : L≤p := by dsimp [L]; omega
  have equiv (t : ℤ) : p≤3*t ↔ L≤t := by dsimp [L];omega
  have eq : (L-1-x)%p=(L-1-r)%p := by
    dsimp [r]
    rw [Int.sub_emod (L-1) x p,Int.sub_emod (L-1) (x%p) p,Int.emod_emod]
  change p≤3*((L-1-x)%p) ↔ p≤3*r
  rw [eq,equiv,equiv]
  by_cases less : r<L
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · have shifted : (L-1-r)%p=(L-1-r+p)%p := by simp
    rw [shifted,Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-- Transfer a modular certificate by a common speed multiplier and independent
coordinate signs. The multiplier need not be invertible for this implication. -/
theorem gridOn_of_signed_scale {ι : Type*} {p : ℕ} (hp : 0<p)
    (v w : ι → ℕ) (selected : ι → Prop) (m : ℤ)
    (equiv : ∀ i, selected i → Int.ModEq (p:ℤ) (w i:ℤ) (m*v i) ∨
      Int.ModEq (p:ℤ) (w i:ℤ) (-(m*v i))) (grid : GridOn w p selected) :
    GridOn v p selected := by
  intro b
  let L : ℤ := ((p:ℤ)+2)/3
  let g (i : ι) := if Int.ModEq (p:ℤ) (w i:ℤ) (m*v i) then b i else L-1-b i
  obtain ⟨k,hk⟩ := grid g
  refine ⟨m*k,fun i hi => ?_⟩
  have hgood := hk i hi
  by_cases eq : Int.ModEq (p:ℤ) (w i:ℤ) (m*v i)
  · have hmod := (eq.mul_right k).add_right (b i)
    change ((w i:ℤ)*k+b i)%(p:ℤ)=(m*v i*k+b i)%(p:ℤ) at hmod
    rw [show g i=b i by simp [g,eq], hmod] at hgood
    rwa [show (v i:ℤ)*(m*k)=m*v i*k by ring]
  · have neg := (equiv i hi).resolve_left eq
    have hmod := (neg.mul_right k).add_right (L-1-b i)
    change ((w i:ℤ)*k+(L-1-b i))%(p:ℤ)= (-(m*v i)*k+(L-1-b i))%(p:ℤ) at hmod
    have algebra : -(m*(v i:ℤ))*k+(L-1-b i)=L-1-((v i:ℤ)*(m*k)+b i) := by ring
    rw [show g i=L-1-b i by simp [g,eq],hmod,algebra] at hgood
    exact (reflected_residue (by exact_mod_cast hp) _).mp hgood

/-- Reindexing runners transports all phases along the same bijection. -/
theorem gridOn_of_reindex {ι κ : Type*} {p : ℕ} (v : ι → ℕ) (selected : ι → Prop)
    (e : κ ≃ ι) (grid : GridOn (fun j => v (e j)) p (fun j => selected (e j))) :
    GridOn v p selected := by
  intro b
  obtain ⟨k,h⟩ := grid (fun j => b (e j))
  exact ⟨k,fun i hi => by simpa using h (e.symm i) (by simpa using hi)⟩


/-- A unit first speed permits normalizing one discrete phase. -/
theorem gridOn_of_normalized {ι : Type*} (v : ι → ℕ) (p : ℕ) (o : ι)
    (selected : ι → Prop) (u : ℤ) (unit : Int.ModEq (p:ℤ) ((v o:ℤ)*u) 1)
    (grid : ∀ b : ι → ℤ, Int.ModEq (p:ℤ) (b o) 0 → ∃ k : ℤ, ∀ i, selected i →
      (p:ℤ)≤3*(((v i:ℤ)*k+b i)%(p:ℤ))) : GridOn v p selected := by
  intro b
  let delta := -u*b o
  let shifted (i : ι) := b i+(v i:ℤ)*delta
  have zero : Int.ModEq (p:ℤ) (shifted o) 0 := by
    have h := (unit.mul_right (-b o)).add_left (b o)
    convert h using 1
    · dsimp [shifted,delta];ring
    · ring
  obtain ⟨k,h⟩ := grid shifted zero
  refine ⟨k+delta,fun i hi => ?_⟩
  convert h i hi using 1
  dsimp [shifted]
  ring_nf

end Shifted
