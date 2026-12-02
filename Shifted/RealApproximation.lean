module
public import Shifted.Structure
@[expose] public section
namespace Shifted
noncomputable section

/-- Pigeonhole simultaneous approximation in five dimensions.
The multiplier is positive, and the integer errors can be made arbitrarily small. -/
theorem simultaneous_integer_approximation (v : Fin 5 → ℝ) {m : ℕ} (hp : 0<m) :
    ∃ q : ℕ, 0<q ∧ ∃ w : Fin 5 → ℤ, ∀ i, |(q:ℝ)*v i-(w i:ℝ)|<1/(m:ℝ) := by
  have mp : (0:ℤ)<m := by exact_mod_cast hp
  have mr : (0:ℝ)<m := by exact_mod_cast hp
  let z (a : Fin (m^5+1)) (i : Fin 5) := ⌊(m:ℝ)*(a.val:ℝ)*v i⌋
  let box (a : Fin (m^5+1)) (i : Fin 5) : Fin m :=
    ⟨((z a i)%(m:ℤ)).toNat,by
      have lo := Int.emod_nonneg (z a i) mp.ne'
      have hi := Int.emod_lt_of_pos (z a i) mp
      omega⟩
  have count : Fintype.card (Fin 5 → Fin m)<Fintype.card (Fin (m^5+1)) := by simp
  obtain ⟨a,b,ne,equal⟩ := Fintype.exists_ne_map_eq_of_card_lt box count
  have ordered : ∃ A B : Fin (m^5+1), B<A ∧ box A=box B := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨b,a,h,equal.symm⟩
    · exact ⟨a,b,h,equal⟩
  obtain ⟨A,B,lt,same⟩ := ordered
  let q := A.val-B.val
  let w (i : Fin 5) := z A i/(m:ℤ)-z B i/(m:ℤ)
  have lt' : B.val<A.val := lt
  have qr : (q:ℝ)=(A.val:ℝ)-B.val := Nat.cast_sub lt'.le
  refine ⟨q,by dsimp [q];omega,w,fun i => ?_⟩
  have eqN := congrArg Fin.val (congrFun same i)
  change (z A i%(m:ℤ)).toNat=(z B i%(m:ℤ)).toNat at eqN
  have eqI : z A i%(m:ℤ)=z B i%(m:ℤ) := by
    have lo := Int.emod_nonneg (z A i) mp.ne'
    have lo' := Int.emod_nonneg (z B i) mp.ne'
    omega
  have exactI : z A i-z B i=(m:ℤ)*w i := by
    have ha := Int.emod_add_mul_ediv (z A i) (m:ℤ)
    have hb := Int.emod_add_mul_ediv (z B i) (m:ℤ)
    dsimp [w]
    linear_combination -ha+hb+eqI
  have exactR : (z A i:ℝ)-(z B i:ℝ)=(m:ℝ)*(w i:ℝ) := by exact_mod_cast exactI
  have bound (X : Fin (m^5+1)) :
      0≤(m:ℝ)*(X.val:ℝ)*v i-(z X i:ℝ) ∧ (m:ℝ)*(X.val:ℝ)*v i-(z X i:ℝ)<1 :=
    ⟨by linarith only [show (z X i:ℝ)≤(m:ℝ)*(X.val:ℝ)*v i from Int.floor_le _],
     by linarith only [show (m:ℝ)*(X.val:ℝ)*v i<(z X i:ℝ)+1 from Int.lt_floor_add_one _]⟩
  have identity : (m:ℝ)*((q:ℝ)*v i-(w i:ℝ))=
      ((m:ℝ)*A.val*v i-(z A i:ℝ))-((m:ℝ)*B.val*v i-(z B i:ℝ)) := by
    rw [qr]
    linear_combination exactR
  have e : |(m:ℝ)*((q:ℝ)*v i-(w i:ℝ))|<1 := by
    rw [identity,abs_lt]
    constructor <;> linarith only [(bound A).1,(bound A).2,(bound B).1,(bound B).2]
  rw [abs_mul,abs_of_pos mr,mul_comm] at e
  exact (lt_div_iff₀ mr).2 e

end
end Shifted
