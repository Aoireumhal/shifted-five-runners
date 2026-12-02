module
public import Shifted.Four.Transfer
public import Shifted.Residues
@[expose] public section
namespace Shifted.Four
def GridOn {ι : Type*} (v : ι → ℕ) (p : ℕ) (selected : ι → Prop) : Prop :=
  ∀ b : ι → ℤ, ∃ k : ℤ, ∀ i, selected i →
    2*(p:ℤ) ≤ 5*(((v i:ℤ)*k+b i)%(p:ℤ))

theorem time_on_modular_grid {ι : Type*} {p : ℕ} (hp : 0 < p) {v : ι → ℕ}
    (selected : ι → Prop)
    (grid : ∀ b : ι → ℤ, ∃ k : ℤ, ∀ i, selected i →
      2*(p:ℤ) ≤ 5 * (((v i:ℤ)*k+b i) % (p:ℤ))) (s : ι → ℝ) :
    ∃ k : ℤ, ∀ i, selected i → Safe (1/5) (s i+(v i:ℝ)*((k:ℝ)/p)) := by
  let b (i : ι) : ℤ := ⌊(p:ℝ)*s i+(p:ℝ)/5⌋
  obtain ⟨k, hk⟩ := grid b
  refine ⟨k, ?_⟩
  intro i selected_i
  let z : ℤ := (v i:ℤ)*k+b i
  let q : ℤ := z/p
  let d : ℤ := z%p
  have hpi : (0:ℤ) < p := by exact_mod_cast hp
  have hpr : (0:ℝ) < p := by exact_mod_cast hp
  have hm : (p:ℤ)*q+d = z := by
    have he := Int.emod_add_mul_ediv z (p:ℤ)
    dsimp [q,d]
    omega
  have hr : d < (p:ℤ) := Int.emod_lt_of_pos _ hpi
  have HD : 2*(p:ℤ) ≤ 5*d := hk i selected_i
  have hm' : (p:ℝ)*(q:ℝ)+(d:ℝ) = (v i:ℝ)*k + (b i:ℝ) := by exact_mod_cast hm
  have hr' : (d:ℝ) + 1 ≤ (p:ℝ) := by exact_mod_cast (show d+1 ≤ (p:ℤ) by omega)
  have HD' : 2*(p:ℝ) ≤ 5*(d:ℝ) := by exact_mod_cast HD
  have hlo : (b i:ℝ) ≤ (p:ℝ)*s i+(p:ℝ)/5 := Int.floor_le _
  have hup : (p:ℝ)*s i+(p:ℝ)/5 < (b i:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨q, ?_, ?_⟩
  · rw [← mul_div_assoc]
    have h : ((q:ℝ)+1/5 - s i) ≤ (v i:ℝ)*k/p :=
      (le_div_iff₀ hpr).2 (by nlinarith)
    linarith
  · rw [← mul_div_assoc]
    have h : (v i:ℝ)*k/p ≤ (q:ℝ)+1-1/5-s i :=
      (div_le_iff₀ hpr).2 (by nlinarith)
    linarith


theorem good_of_modular_grid {p : ℕ} (hp : 0 < p) {v : Fin 4 → ℕ}
    (grid : ∀ b : Fin 4 → ℤ, ∃ k : ℤ, ∀ i,
      2*(p:ℤ) ≤ 5 * (((v i:ℤ)*k+b i) % (p:ℤ))) : Good v := by
  intro s
  obtain ⟨k,h⟩ := time_on_modular_grid hp (v:=v) (fun _ => True)
    (fun b => (grid b).imp (fun k hk i _ => hk i)) s
  exact ⟨(k:ℝ)/p,fun i => h i trivial⟩

/-- Reflection about the middle of the forbidden residue segment preserves
whether a residue is good. The lemma covers composite as well as prime moduli. -/
theorem reflected_residue {p : ℤ} (hp : 0<p) (x : ℤ) :
    2*p≤5*((((2*p+4)/5)-1-x)%p) ↔ 2*p≤5*(x%p) := by
  let L := (2*p+4)/5
  let r := x%p
  have low : 0≤r := Int.emod_nonneg _ hp.ne'
  have high : r<p := Int.emod_lt_of_pos _ hp
  have lpos : 0<L := by dsimp [L]; omega
  have lsmall : L≤p := by dsimp [L]; omega
  have equiv (t : ℤ) : 2*p≤5*t ↔ L≤t := by dsimp [L];omega
  have eq : (L-1-x)%p=(L-1-r)%p := by
    dsimp [r]
    rw [Int.sub_emod (L-1) x p,Int.sub_emod (L-1) (x%p) p,Int.emod_emod]
  change 2*p≤5*((L-1-x)%p) ↔ 2*p≤5*r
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
  let L : ℤ := (2*(p:ℤ)+4)/5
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
      2*(p:ℤ)≤5*(((v i:ℤ)*k+b i)%(p:ℤ))) : GridOn v p selected := by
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

end Shifted.Four
