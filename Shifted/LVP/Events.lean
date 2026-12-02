module
public import Shifted.LVP.Orient
public import Shifted.Plane
public meta import Shifted.LVP.Orient
public meta import Shifted.Plane

@[expose] public section
namespace Shifted.LVP.Geo
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def rootSum (k : T) (u : J → ℤ) : ℤ := ∑ i : J,cf k i*u i

def minorZ (u v : J → ℤ) (j : I) : ℤ :=
  let p := pair j
  u p.1*v p.2-u p.2*v p.1

def wedge (k l : T) : Lin := List.ofFn fun j : I =>
  let p := pair j
  cf k p.1*cf l p.2-cf k p.2*cf l p.1

theorem wedge_eval (k l : T) (u v : J → ℤ) :
    dot (wedge k l) (fun j => (minorZ u v j:ℚ))=
      ((rootSum k u*rootSum l v-rootSum l u*rootSum k v:ℤ):ℚ) := by
  simp [dot,wedge,entry,entry_ofFn,minorZ,pair,pairs,rootSum,Fin.sum_univ_succ]
  ring

def pool (k : T) := Shapes.partners[k.val]?.getD []

def proportionalRow (a b : Lin) (c : ℤ) := decide (∀ i : I,entry a i=c*entry b i)

def coveredWedge (k l : T) := (pool k).any fun r => ([1,-1,2,-2] : List ℤ).any fun c => proportionalRow (wedge k l) r c

theorem all_wedges : ∀ k l : T,k≠l → coveredWedge k l=true := by native_decide

theorem partnerPool_mem : ∀ P∈Shapes.partners,∃ k : T,pool k=P := by
  intro P h
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  have len : Shapes.partners.length=25 := by decide
  refine ⟨⟨i,by simpa [len] using hi⟩,?_⟩
  simp [pool,List.getElem?_eq_getElem hi,he]

theorem zero_partner {k l : T} (ne : k≠l) (u v : J → ℤ)
    (hz : rootSum k u*rootSum l v-rootSum l u*rootSum k v=0) :
    ∃ r∈pool k,dot r (fun j => (minorZ u v j:ℚ))=0 := by
  obtain ⟨r,hr,inner⟩ := List.any_eq_true.mp (all_wedges k l ne)
  obtain ⟨c,hc,prop⟩ := List.any_eq_true.mp inner
  have hn : c≠0 := by simp at hc; rcases hc with rfl|rfl|rfl|rfl <;> decide
  have pr := of_decide_eq_true prop
  have eq : dot (wedge k l) (fun j => (minorZ u v j:ℚ))=
      (c:ℚ)*dot r (fun j => (minorZ u v j:ℚ)) := by
    unfold dot; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; rw [pr j,Int.cast_mul]; ring
  rw [wedge_eval,hz,Int.cast_zero] at eq
  exact ⟨r,hr,(mul_eq_zero.mp eq.symm).resolve_left (by exact_mod_cast hn)⟩

def transformed (o : Order) (u : J → ℤ) : J → ℤ := fun i => sign o i*u (source o i)

theorem root_transformed {o : Order} (h : orderLabels o) (k : T) (u : J → ℤ) :
    rootSum k (transformed o u) = unit o k*rootSum (target o k) u := by
  have ext (i : J) : cf k i * transformed o u i =
      ∑ j : J,(if source o i=j then cf k i*sign o i else 0)*u j := by
    simp [ite_mul,transformed,mul_assoc]
  unfold rootSum
  simp_rw [ext]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  rw [← Finset.sum_mul,h.2.2 k j,mul_assoc]

theorem root_linear (k : T) (a b : ℤ) (u v : J → ℤ) :
    rootSum k (fun i => a*u i+b*v i)=a*rootSum k u+b*rootSum k v := by
  simp only [rootSum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;ring

end Shifted.LVP.Geo
