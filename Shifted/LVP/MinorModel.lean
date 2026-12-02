module
public import Shifted.LVP.Label

@[expose] public section
namespace Shifted.LVP.Geo
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def caseC (s : Fin 6) : Conditions := match s.val with
  | 0 => Shapes.C11111 | 1 => Shapes.C2111 | 2 => Shapes.C221 | 3 => Shapes.C311 | 4 => Shapes.C32 | _ => Shapes.C41

def caseA (s : Fin 6) : Rows := match s.val with
  | 0 => Shapes.root11111 | 1 => Shapes.root2111 | 2 => Shapes.root221 | 3 => Shapes.root311 | 4 => Shapes.root32 | _ => Shapes.root41

def outside (s : Fin 6) (i : J) : J := ((List.ofFn (fun j : J => j)).find? fun j => group s i != group s j).getD 0

def number (i j : J) : I := ((List.ofFn (fun k : I => k)).find? fun k =>
  (pair k == (i,j)) || (pair k == (j,i))).getD 0

def tied (s : Fin 6) (k : I) := group s (pair k).1=group s (pair k).2
instance (s : Fin 6) (k : I) : Decidable (tied s k) := by unfold tied; infer_instance

def delta (k u : I) : ℤ := if u=k then 1 else 0

def posRow (s : Fin 6) (k u : I) : ℤ := if tied s k then
  let h := outside s (pair k).1
  delta (number (pair k).2 h) u - delta (number (pair k).1 h) u
  else delta k u

theorem pair_order : ∀ k : I,(pair k).1<(pair k).2 := by decide

theorem number_pair : ∀ i j : J,i≠j → pair (number i j)=(i,j) ∨ pair (number i j)=(j,i) := by decide

theorem outside_group : ∀ (s : Fin 6) (j : J),group s j≠group s (outside s j) := by decide

theorem base_rows : ∀ (s : Fin 6) (i j : I),entry (atRow (caseA s) i) j = if tied s i then 0 else delta i j := by decide

theorem case_partners (s : Fin 6) : (caseC s).partners=Shapes.partners := by fin_cases s <;> rfl

theorem case_quads (s : Fin 6) : (caseC s).quadrics=Shapes.plucker := by fin_cases s <;> rfl

theorem all_pos_rows : ∀ s : Fin 6,(caseC s).positive.all (fun r => decide (∃ k : I,∀ j,entry r j=posRow s k j))=true := by decide

private theorem delta_dot (k : I) (u : Coords) : (∑ i : I,(delta k i:ℚ)*u i)=u k := by simp [delta,ite_mul]

private theorem row_value (s : Fin 6) (r : Lin) (hr : r∈(caseC s).positive) (u : Coords) :
    ∃ k : I,dot r u=if tied s k then
       u (number (pair k).2 (outside s (pair k).1))-u (number (pair k).1 (outside s (pair k).1)) else u k := by
  obtain ⟨k,hk⟩ := of_decide_eq_true (List.all_eq_true.mp (all_pos_rows s) r hr)
  refine ⟨k,?_⟩
  unfold dot
  by_cases h : tied s k
  · simp only [hk,posRow,h,if_true,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,delta_dot]
  · simp only [hk,posRow,h,if_false,delta_dot]

def slope (u v : J → ℤ) (i : J) : ℚ := (v i:ℚ)/(u i:ℚ)
def spacing (o : Order) (u v : J → ℤ) (i j : J) : ℚ :=
  (u (source o i):ℚ)*(u (source o j):ℚ)*|slope u v (source o j)-slope u v (source o i)|

def minors (o : Order) (u v : J → ℤ) : Coords := fun k => (minorZ (transformed o u) (transformed o v) k:ℚ)

private theorem unsigned {o : Order} {u v : J → ℤ} (hu : ∀ i,0<u i)
    (h : isOrdered (orderRank (slope u v)) o) (k : I) :
    minors o u v k=spacing o u v (pair k).1 (pair k).2 := by
  let i := (pair k).1; let j := (pair k).2
  have mult (t : J) : (v t:ℚ)=(u t:ℚ)*slope u v t := by
    have hn : (u t:ℚ)≠0 := by exact_mod_cast (hu t).ne'
    unfold slope;field_simp
  have fact : minors o u v k=(sign o i*sign o j:ℤ)*(u (source o i):ℚ)*(u (source o j):ℚ)*
      (slope u v (source o j)-slope u v (source o i)) := by
    change ((sign o i*u (source o i)*(sign o j*v (source o j))-sign o j*u (source o j)*(sign o i*v (source o i)):ℤ):ℚ)=_
    push_cast;rw [mult (source o i),mult (source o j)];ring
  rw [fact]
  change _= (u (source o i):ℚ)*(u (source o j):ℚ)*|slope u v (source o j)-slope u v (source o i)|
  have signCase := h.2 i j (pair_order k)
  split at signCase
  · rw [slope_eq _ signCase.1];simp
  · rcases signCase with ⟨sr,ss⟩|⟨sr,ss⟩
    · rw [ss,abs_of_pos (sub_pos.mpr (slope_lt _ sr))];simp
    · rw [ss,abs_of_neg (sub_neg.mpr (slope_lt _ sr))];push_cast;ring

private theorem spacing_symm (o : Order) (u v : J → ℤ) (i j : J) :
    spacing o u v i j=spacing o u v j i := by
  unfold spacing;rw [abs_sub_comm,mul_comm (u (source o i):ℚ)]

private theorem indexed {o : Order} {u v : J → ℤ} (hu : ∀ i,0<u i)
    (h : isOrdered (orderRank (slope u v)) o) {i j : J} (ne : i≠j) :
    minors o u v (number i j)=spacing o u v i j := by
  rw [unsigned hu h]
  rcases number_pair i j ne with e|e
  · rw [e]
  · rw [e];exact spacing_symm o u v j i

private theorem separated {o : Order} {u v : J → ℤ}
    (h : isOrdered (orderRank (slope u v)) o) {i j : J} (diff : group o.shape i≠group o.shape j) :
    slope u v (source o i)≠slope u v (source o j) := by
  have f (i j : J) (lt : i<j) (diff : group o.shape i≠group o.shape j) :
      slope u v (source o i)≠slope u v (source o j) := by
    have q := h.2 i j lt
    simp only [diff,if_false] at q
    rcases q with ⟨r,_⟩|⟨r,_⟩
    · exact (slope_lt _ r).ne
    · exact (slope_lt _ r).ne'
  rcases lt_trichotomy i j with e|e|e
  · exact f i j e diff
  · exact False.elim (diff (congrArg (group o.shape) e))
  · exact (f j i e diff.symm).symm

theorem model_positivity {o : Order} {u v : J → ℤ} (hu : ∀ i,0<u i) (mono : StrictMono u)
    (h : isOrdered (orderRank (slope u v)) o) : ∀ r∈(caseC o.shape).positive,0<dot r (minors o u v) := by
  intro r hr
  obtain ⟨k,e⟩ := row_value o.shape r hr (minors o u v)
  rw [e]
  let i := (pair k).1
  let j := (pair k).2
  have pos (t : J) : (0:ℚ)<u (source o t) := by exact_mod_cast hu _
  split
  next same =>
    change group o.shape i=group o.shape j at same
    let a := outside o.shape i
    have diff : group o.shape i≠group o.shape a := outside_group _ _
    have diff' : group o.shape j≠group o.shape a := same ▸ diff
    have info := h.2 i j (pair_order k)
    simp only [same,if_true] at info
    have sl := slope_eq _ info.1
    have jump : 0 < |slope u v (source o a)-slope u v (source o j)| := abs_pos.mpr (sub_ne_zero.mpr (separated h diff').symm)
    have strict : (u (source o i):ℚ)<u (source o j) := by exact_mod_cast mono info.2
    rw [indexed hu h (fun t => diff' (congrArg (group o.shape) t)),indexed hu h (fun t => diff (congrArg (group o.shape) t))]
    change 0<spacing o u v j a-spacing o u v i a
    unfold spacing;rw [sl,← sub_mul,← sub_mul]
    exact mul_pos (mul_pos (sub_pos.mpr strict) (pos a)) jump
  next diff =>
    change group o.shape i≠group o.shape j at diff
    rw [unsigned hu h]
    exact mul_pos (mul_pos (pos i) (pos j)) (abs_pos.mpr (sub_ne_zero.mpr (separated h diff).symm))

theorem plucker_valid (u v : J → ℤ) : ∀ q∈Shapes.plucker,quadVal q (fun j => (minorZ u v j:ℚ))=0 := by
  intro q h
  simp only [Shapes.plucker,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num [quadVal,minorZ,pair,pairs] <;> push_cast <;> ring

def params (s : Fin 6) (x : Coords) : Coords := fun i => if tied s i then 1 else x i

theorem root_param {o : Order} {u v : J → ℤ} (hu : ∀ i,0<u i)
    (h : isOrdered (orderRank (slope u v)) o) :
    ∃ z : Coords,(∀ i,0<z i) ∧ matVal (caseA o.shape) z=minors o u v := by
  let s := o.shape
  let x := minors o u v
  refine ⟨params s x,?_,?_⟩
  · intro i
    by_cases e : tied s i
    · simp [params,e]
    · simp only [params,e,if_false]
      rw [show x i=spacing o u v (pair i).1 (pair i).2 from unsigned hu h i]
      unfold spacing
      have h1 : (0:ℚ)<u (source o (pair i).1) := by exact_mod_cast hu _
      have h2 : (0:ℚ)<u (source o (pair i).2) := by exact_mod_cast hu _
      exact mul_pos (mul_pos h1 h2) (abs_pos.mpr (sub_ne_zero.mpr (separated h e).symm))
  · funext i
    change (∑ j : I,(entry (atRow (caseA s) i) j:ℚ)*params s x j)=x i
    simp_rw [base_rows s i]
    by_cases e : tied s i
    · simp only [e,if_true,Int.cast_zero,zero_mul,Finset.sum_const_zero]
      have qq := h.2 (pair i).1 (pair i).2 (pair_order i)
      change group o.shape (pair i).1=group o.shape (pair i).2 at e
      simp only [e,if_true] at qq
      rw [show x i=spacing o u v (pair i).1 (pair i).2 from unsigned hu h i]
      simp [spacing,slope_eq _ qq.1]
    · simp only [e,if_false,delta_dot,params]

end Shifted.LVP.Geo
