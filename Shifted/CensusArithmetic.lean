module
public import Shifted.ScanMachine
public import Shifted.ShapeKeys

@[expose] public section
namespace Shifted.Scan
open Shape

/-- The first four positions are sorted by a five-comparator network. -/
def quartet (a b c d e : ℕ) : Row :=
  let l := min a b
  let h := max a b
  let l' := min c d
  let h' := max c d
  ⟨min l l',min (max l l') (min h h'),max (max l l') (min h h'),max h h',e⟩

theorem quartet_sorted (a b c d e : ℕ) :
    let q := quartet a b c d e
    q.a≤q.b ∧ q.b≤q.c ∧ q.c≤q.d := by dsimp [quartet];omega

theorem quartet_bound {a b c d n : ℕ} (e : ℕ) (ha : a≤n) (hb : b≤n) (hc : c≤n) (hd : d≤n) :
    (quartet a b c d e).d≤n := by dsimp [quartet];omega

def fourNetwork : List (Fin 5 × Fin 5) := [(0,1),(2,3),(0,2),(1,3),(1,2)]

theorem compareSwap_get (x : Row) (i j n : Fin 5) :
    (compareSwap x i j).get n=(if n=i then min (x.get i) (x.get j) else if n=j then max (x.get i) (x.get j) else x.get n) := by
  by_cases tie : x.get i≤x.get j
  · by_cases ni : n=i <;> by_cases nj : n=j <;> simp [compareSwap,tie,ni,nj,min_eq_left tie,max_eq_right tie] <;> grind
  · have back := le_of_not_ge tie
    by_cases ni : n=i <;> by_cases nj : n=j <;> simp [compareSwap,tie,ni,nj,min_eq_right back,max_eq_left back,Equiv.swap_apply_def] <;> grind

theorem quartet_perm (a b c d e : ℕ) :
    ∃ σ : Fin 5 ≃ Fin 5, ∀ i, (⟨a,b,c,d,e⟩ : Row).get (σ i)=(quartet a b c d e).get i := by
  /- The finite switch network uses existing equivalences at each comparison. -/
  have sw (x : Row) (i j : Fin 5) : ∃ τ : Fin 5 ≃ Fin 5, (compareSwap x i j).get=x.get ∘ τ := by
    by_cases h : x.get i≤x.get j
    · exact ⟨Equiv.refl _,by simp [compareSwap,h]⟩
    · exact ⟨Equiv.swap i j,by funext k;simp [compareSwap,h]⟩
  let r := (⟨a,b,c,d,e⟩ : Row)
  let x1 := compareSwap r 0 1
  let x2 := compareSwap x1 2 3
  let x3 := compareSwap x2 0 2
  let x4 := compareSwap x3 1 3
  let x5 := compareSwap x4 1 2
  obtain ⟨s1,h1⟩ := sw r 0 1
  obtain ⟨s2,h2⟩ := sw x1 2 3
  obtain ⟨s3,h3⟩ := sw x2 0 2
  obtain ⟨s4,h4⟩ := sw x3 1 3
  obtain ⟨s5,h5⟩ := sw x4 1 2
  refine ⟨((((s5.trans s4).trans s3).trans s2).trans s1),fun i => ?_⟩
  have compose : x5.get i=r.get (s1 (s2 (s3 (s4 (s5 i))))) := by
    calc
      _=x4.get (s5 i) := congrFun h5 i
      _=x3.get (s4 (s5 i)) := congrFun h4 _
      _=x2.get (s3 (s4 (s5 i))) := congrFun h3 _
      _=x1.get (s2 (s3 (s4 (s5 i)))) := congrFun h2 _
      _=_ := congrFun h1 _
  apply compose.symm.trans
  fin_cases i <;> (simp only [x5,x4,x3,x2,x1,compareSwap_get,r]; norm_num [Row.get,Shifted.fiveTuple,quartet] <;> omega)

/-- Lexicographic combinadic rank of an ordered nondecreasing quartet. -/
def rank4 (a b c d : ℕ) : ℕ := a+(b+1)*b/2+(c+2)*(c+1)*c/6+(d+3)*(d+2)*(d+1)*d/24

def rank3 (a b c : ℕ) : ℕ := a+(b+1)*b/2+(c+2)*(c+1)*c/6

end Shifted.Scan
