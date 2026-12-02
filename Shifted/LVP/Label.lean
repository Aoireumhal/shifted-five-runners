module
public import Shifted.LVP.Events

@[expose] public section
namespace Shifted.LVP.Geo
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def event (k : T) : RootLabel := match k.val with
  | 0 => .single 0
  | 1 => .single 1
  | 2 => .single 2
  | 3 => .single 3
  | 4 => .single 4
  | 5 => .plus 0 1 (by decide)
  | 6 => .minus 0 1 (by decide)
  | 7 => .plus 0 2 (by decide)
  | 8 => .minus 0 2 (by decide)
  | 9 => .plus 0 3 (by decide)
  | 10 => .minus 0 3 (by decide)
  | 11 => .plus 0 4 (by decide)
  | 12 => .minus 0 4 (by decide)
  | 13 => .plus 1 2 (by decide)
  | 14 => .minus 1 2 (by decide)
  | 15 => .plus 1 3 (by decide)
  | 16 => .minus 1 3 (by decide)
  | 17 => .plus 1 4 (by decide)
  | 18 => .minus 1 4 (by decide)
  | 19 => .plus 2 3 (by decide)
  | 20 => .minus 2 3 (by decide)
  | 21 => .plus 2 4 (by decide)
  | 22 => .minus 2 4 (by decide)
  | 23 => .plus 3 4 (by decide)
  | _ => .minus 3 4 (by decide)
def pairNum (i j : J) : ℕ := match i.val,j.val with
  | 0,1 => 0
  | 0,2 => 1
  | 0,3 => 2
  | 0,4 => 3
  | 1,2 => 4
  | 1,3 => 5
  | 1,4 => 6
  | 2,3 => 7
  | 2,4 => 8
  | 3,4 => 9
  | _,_ => 0
def eventIdx : RootLabel → T
  | .single i => Fin.ofNat 25 i.val
  | .plus i j _ => Fin.ofNat 25 (5+2*pairNum i j)
  | .minus i j _ => Fin.ofNat 25 (6+2*pairNum i j)
theorem event_idx (r : RootLabel) : event (eventIdx r)=r := by
  cases r with
  | single i => fin_cases i <;> rfl
  | plus i j h => fin_cases i <;> fin_cases j <;> first | rfl | exact (absurd h (by decide))
  | minus i j h => fin_cases i <;> fin_cases j <;> first | rfl | exact (absurd h (by decide))
theorem event_eval (k : T) (u : J → ℤ) : (event k).eval u=rootSum k u := by
  fin_cases k <;> simp [event,rootSum,rootRows,cf,Fin.sum_univ_succ,RootLabel.eval] <;> ring

private theorem transform_zero {o : Order} (ho : orderLabels o) (k : T) (u : J → ℤ) :
    rootSum k (transformed o u)=0 ↔ rootSum (target o k) u=0 := by
  rw [root_transformed ho]
  rcases ho.2.1 k with h|h <;> simp [h]

theorem unique_original {o : Order} (ho : orderLabels o) (u : J → ℤ)
    (h : ∃! k : T,rootSum k (transformed o u)=0) : ∃! r : RootLabel,r.eval u=0 := by
  obtain ⟨k,hk,only⟩ := h
  refine ⟨event (target o k),by change (event (target o k)).eval u=0; rw [event_eval]; exact (transform_zero ho k u).mp hk,?_⟩
  intro r hr
  obtain ⟨j,hj⟩ := ho.1.2 (eventIdx r)
  have h0 : rootSum (target o j) u=0 := by rw [hj,← event_eval,event_idx];exact hr
  have eq := only j ((transform_zero ho j u).mpr h0)
  simpa [← hj,eq] using (event_idx r).symm

theorem all_partners {o : Order} (ho : orderLabels o) (u v : J → ℤ)
    (bad : ¬∃ a b : ℤ, ∃! r : RootLabel,r.eval (fun i => a*u i+b*v i)=0) :
    ∀ P∈Shapes.partners, ∃ r∈P,dot r (fun j => (minorZ (transformed o u) (transformed o v) j:ℚ))=0 := by
  intro P hP
  obtain ⟨k,rfl⟩ := partnerPool_mem P hP
  let U := transformed o u
  let V := transformed o v
  let a := rootSum k V
  let b := -rootSum k U
  have form : transformed o (fun i => a*u i+b*v i) = fun i => a*U i+b*V i := by
    funext i; simp [transformed,U,V];ring
  have hh : ∃ l : T,k≠l ∧ rootSum k U*rootSum l V-rootSum l U*rootSum k V=0 := by
    by_contra! nope
    apply bad
    refine ⟨a,b,unique_original ho _ ?_⟩
    rw [form]
    refine ⟨k,by change rootSum k (fun i => a*U i+b*V i)=0; rw [root_linear];dsimp [a,b];ring,?_⟩
    intro j hj
    by_contra ne
    apply nope j (Ne.symm ne)
    change rootSum j (fun i => a*U i+b*V i)=0 at hj
    rw [root_linear] at hj
    dsimp [a,b] at hj
    linear_combination -hj
  obtain ⟨l,hl,eq⟩ := hh
  exact zero_partner hl U V eq
end Shifted.LVP.Geo
