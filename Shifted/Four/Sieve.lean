module
public import Shifted.Four.Atlas
public import Shifted.PhaseCover.FourCases
@[expose] public section
namespace Shifted.Four.Sieve

def permutations : List (Fin 4 → Fin 4) := [![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]]

def order (k : Fin 24) : Fin 4 → Fin 4 := permutations[k.val]?.getD id

theorem permutes : ∀ k : Fin 24, Function.Bijective (order k) := by unfold Function.Bijective Function.Injective Function.Surjective;decide

def signed (p m : ℕ) (v w : Fin 4 → ℕ) (k : Fin 24) := decide (∀ j : Fin 4,
  Int.ModEq (p:ℤ) (w j:ℤ) ((m:ℤ)*(v (order k j):ℤ)) ∨ Int.ModEq (p:ℤ) (w j:ℤ) (-((m:ℤ)*(v (order k j):ℤ))))

def gcd4 (v : Fin 4 → ℕ) := (v 0).gcd (v 1) |>.gcd ((v 2).gcd (v 3))

private theorem primitive_gcd {v : Fin 4 → ℕ} (h : Primitive v) : gcd4 v=1 := by
  apply h
  have ab := Nat.gcd_dvd_left ((v 0).gcd (v 1)) ((v 2).gcd (v 3))
  have cd := Nat.gcd_dvd_right ((v 0).gcd (v 1)) ((v 2).gcd (v 3))
  intro i;fin_cases i
  · exact dvd_trans ab (Nat.gcd_dvd_left _ _)
  · exact dvd_trans ab (Nat.gcd_dvd_right _ _)
  · exact dvd_trans cd (Nat.gcd_dvd_left _ _)
  · exact dvd_trans cd (Nat.gcd_dvd_right _ _)

abbrev Classes := Array (ℕ × ℕ)

def Certified (E : Classes) := ∀ (i p z : ℕ),E[i]?=some (p,z) → 0<p ∧ GridOn (Atlas.decode z) p (fun _ => True)

def accepts (E : Classes) (tag : ℕ) (v : Fin 4 → ℕ) : Bool :=
  if tag=0 then gcd4 v != 1 || decide (v∈PhaseCover.Four.examples)
  else let raw := tag-1
       E[raw/24/128]?.any (fun row => signed row.1 (raw/24%128) v (Atlas.decode row.2) (Fin.ofNat 24 raw))

theorem accept_sound {E : Classes} (hc : Certified E) {tag : ℕ} {v : Fin 4 → ℕ}
    (hp : Primitive v) (ok : accepts E tag v=true) : Good v := by
  by_cases zero : tag=0
  · simp [accepts,zero,primitive_gcd hp] at ok
    exact PhaseCover.Four.every_example ok
  · simp only [accepts,zero,if_false] at ok
    obtain ⟨⟨p,z⟩,lk,h⟩ := (Option.any_eq_true _ _).mp ok
    obtain ⟨pos,grid⟩ := hc _ p z lk
    let k : Fin 24 := Fin.ofNat 24 (tag-1)
    let e := Equiv.ofBijective (order k) (permutes k)
    have resulting : GridOn v p (fun _ => True) := by
      apply gridOn_of_reindex _ _ e
      apply gridOn_of_signed_scale pos _ (Atlas.decode z) _ (((tag-1)/24%128:ℕ):ℤ) _ grid
      exact fun j _ => of_decide_eq_true h j
    apply good_of_modular_grid pos
    exact fun b => (resulting b).imp (fun k hk i => hk i trivial)

/-- Fixed-width base-64 words. Each word is only a candidate certificate index. -/
def digit (n : ℕ) := if 65≤n ∧ n≤90 then n-65 else if 97≤n ∧ n≤122 then n-71 else
  if 48≤n ∧ n≤57 then n+4 else if n=43 then 62 else 63

def word (data : ByteArray) (idx : ℕ) :=
  let atByte := fun j : ℕ => digit (data[4*idx+j]?.getD 0).toNat
  ((atByte 0*64+atByte 1)*64+atByte 2)*64+atByte 3

def offset (a b c d : ℕ) (starts : Array ℕ) :=
  let n := c-(b+1)
  starts[b]?.getD 0 + (n*(179-a-b-2*(b+1))-n*(n-1)) + (d-(c+1))

def inspect (E : Classes) (a : ℕ) (starts : Array ℕ) (data : ByteArray) : Bool :=
  (List.range 180).all (fun b => decide (b≤a) || (List.range 180).all (fun c => decide (c≤b) ||
    (List.range (179-a-b-2*c)).all (fun j => let d := c+1+j
      accepts E (word data (offset a b c d starts)) ![a,b,c,d])))

theorem inspected {E : Classes} (hc : Certified E) (a b c d : ℕ) (ab : a<b) (bc : b<c) (cd : c<d)
    (small : a+b+c+d<180) (starts : Array ℕ) (data : ByteArray) (ok : inspect E a starts data=true)
    (hp : Primitive ![a,b,c,d]) : Good ![a,b,c,d] := by
  have hb := List.all_eq_true.mp ok b (List.mem_range.mpr (by omega))
  simp only [decide_eq_false (not_le_of_gt ab),Bool.false_or] at hb
  have hcc := List.all_eq_true.mp hb c (List.mem_range.mpr (by omega))
  simp only [decide_eq_false (not_le_of_gt bc),Bool.false_or] at hcc
  have hd := List.all_eq_true.mp hcc (d-(c+1)) (List.mem_range.mpr (by omega))
  have eq : c+1+(d-(c+1))=d := by omega
  simp only [eq] at hd
  exact accept_sound hc hp hd
end Shifted.Four.Sieve
