module
public import Shifted.Four.Height
public import Shifted.Four.Sieve
public import Shifted.TwoAuxiliary
public import Mathlib.Data.Fin.Tuple.Sort
@[expose] public section
namespace Shifted.Four
noncomputable section

def SmallVerified : Prop := ∀ a b c d : ℕ,0<a → a<b → b<c → c<d → a+b+c+d<180 →
    Primitive ![a,b,c,d] → Good ![a,b,c,d]

private theorem sorted_good (small : SmallVerified) (v : Fin 4 → ℕ) (pos : ∀ i,0<v i)
    (mono : StrictMono v) (prim : Primitive v) : Good v := by
  by_contra fail
  have cap := height_bound Chart.two_auxiliary_clearance mono pos prim fail
  have id : ![v 0,v 1,v 2,v 3]=v := by funext i;fin_cases i <;> rfl
  have sum : v 0+v 1+v 2+v 3<180 := by simpa [Fin.sum_univ_succ,add_assoc] using cap
  have good := small (v 0) (v 1) (v 2) (v 3) (pos _) (mono (by decide)) (mono (by decide)) (mono (by decide)) sum (id ▸ prim)
  exact fail (id ▸ good)

theorem four_of_small (small : SmallVerified) : FourSpeed := by
  intro w inj pos s
  let e := Tuple.sort w
  let v := w ∘ e
  have inc : StrictMono v := (Tuple.monotone_sort w).strictMono_of_injective (inj.comp e.injective)
  let g := Finset.univ.gcd v
  have divides (i : Fin 4) : g∣v i := Finset.gcd_dvd (Finset.mem_univ i)
  have gp : 0<g := Nat.pos_of_dvd_of_pos (divides 0) (pos (e 0))
  let u (i : Fin 4) := v i/g
  have recov (i : Fin 4) : g*u i=v i := Nat.mul_div_cancel' (divides i)
  have up (i) : 0<u i := by
    have val : 0<v i := pos _
    rw [← recov] at val;exact Nat.pos_of_mul_pos_left val
  have um : StrictMono u := by
    intro i j ij
    have lt := inc ij
    rw [← recov i,← recov j] at lt
    exact Nat.lt_of_mul_lt_mul_left lt
  have primitive : Primitive u := by
    intro d hd
    have h : g*d∣g := Finset.dvd_gcd (fun i _ => recov i ▸ Nat.mul_dvd_mul_left g (hd i))
    have h' : g*d∣g*1 := by simpa using h
    exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_left gp h')
  obtain ⟨t,ht⟩ := sorted_good small u up um primitive (s ∘ e)
  refine ⟨t/g,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  have gr : (g:ℝ)≠0 := by exact_mod_cast gp.ne'
  have cv : (v j:ℝ)=(g:ℝ)*(u j:ℝ) := by exact_mod_cast (recov j).symm
  change Safe (1/5) (s (e j)+(v j:ℝ)*(t/g))
  rw [cv,show (g:ℝ)*(u j:ℝ)*(t/g)=(u j:ℝ)*t by field_simp]
  exact ht j
end
end Shifted.Four
