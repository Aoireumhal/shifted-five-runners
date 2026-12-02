module
public import Shifted
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace Shifted

def ThreeSpeed : Prop := ∀ (w : Fin 3 → ℕ), Function.Injective w → (∀ i,0<w i) →
  ∀ s : Fin 3 → ℝ, ∃ t : ℝ, ∀ i, Safe (1/4) (s i+(w i:ℝ)*t)

namespace ThreeProof
noncomputable section

/-- Even half-cells form one half-open semicircle contained in the closed target. -/
def halfLevel (x : ℝ) : ℤ := ⌊2*x-1/2⌋

private theorem level_safe {x : ℝ} (h : halfLevel x%2=0) : Safe (1/4) x := by
  have h₁ := Int.floor_le (2*x-1/2)
  have h₂ := Int.lt_floor_add_one (2*x-1/2)
  have he : 2*(halfLevel x/2)=halfLevel x := by omega
  have cc := congrArg (fun t : ℤ => (t:ℝ)) he
  change (⌊2*x-1/2⌋:ℝ) ≤ _ at h₁
  change _ < (⌊2*x-1/2⌋:ℝ)+1 at h₂
  push_cast at cc
  unfold halfLevel at cc
  exact ⟨⌊2*x-1/2⌋/2,by linarith,by linarith⟩

private theorem level_shift (x : ℝ) (k : ℤ) : halfLevel (x+(k:ℝ)/2)=halfLevel x+k := by
  unfold halfLevel
  rw [show 2*(x+(k:ℝ)/2)-1/2=(2*x-1/2)+(k:ℝ) by ring,Int.floor_add_intCast]

private theorem endpoint (k : ℤ) : Safe (1/4) (1/4+(k:ℝ)/2) := by
  have rem : k=2*(k/2)+k%2 := by omega
  have eq := congrArg (fun n : ℤ => (n:ℝ)) rem
  push_cast at eq
  have lo : (0:ℝ)≤(k%2:ℤ) := by exact_mod_cast Int.emod_nonneg k (by decide : (2:ℤ)≠0)
  have hi : ((k%2:ℤ):ℝ)≤1 := by exact_mod_cast (show k%2≤1 by omega)
  exact ⟨k/2,by linarith,by linarith⟩

private theorem flip (x : ℝ) (n : ℕ) (odd : n%2=1) : Safe (1/4) x ∨ Safe (1/4) (x+(n:ℝ)/2) := by
  by_cases h : halfLevel x%2=0
  · exact Or.inl (level_safe h)
  · right;apply level_safe
    rw [← Int.cast_natCast n,level_shift]
    have p : (n:ℤ)%2=1 := by exact_mod_cast odd
    omega

/-- Sample the two slower runners when the fastest is at an endpoint of the safe semicircle. -/
def sample (x : ℝ) (v b n : ℕ) : ℤ := ⌊2*x-1/2+(v:ℝ)*n/b⌋

private theorem sample_shift (x : ℝ) (v b n : ℕ) (hb : 0<b) :
    sample x v b (n+b)=sample x v b n+(v:ℤ) := by
  have bn : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
  simp only [sample,Nat.cast_add]
  rw [show 2*x-1/2+(v:ℝ)*(n+b)/b=(2*x-1/2+(v:ℝ)*n/b)+((v:ℤ):ℝ) by push_cast;field_simp;ring,
    Int.floor_add_intCast]

private theorem sample_step (x : ℝ) (v b n : ℕ) (vb : v<b) :
    sample x v b n≤sample x v b (n+1) ∧ sample x v b (n+1)≤sample x v b n+1 := by
  have bp : (0:ℝ)<b := by exact_mod_cast Nat.zero_lt_of_lt vb
  have dv : 0≤(v:ℝ)/b := by positivity
  have du : (v:ℝ)/b≤1 := (div_le_one bp).mpr (by exact_mod_cast vb.le)
  let y := 2*x-1/2+(v:ℝ)*n/b
  have q : sample x v b (n+1)=⌊y+(v:ℝ)/b⌋ := by unfold sample;dsimp [y];push_cast;congr 1;ring
  rw [q]
  change ⌊y⌋ ≤ ⌊y+(v:ℝ)/b⌋ ∧ ⌊y+(v:ℝ)/b⌋ ≤ ⌊y⌋+1
  exact ⟨Int.floor_mono (by linarith),by rw [← Int.floor_add_one];exact Int.floor_mono (by linarith)⟩

private theorem two_odd_grid (a c b : ℕ) (ac : a<c) (cb : c<b) (oa : a%2=1) (oc : c%2=1)
    (x y : ℝ) : ∃ n : ℕ,sample x a b n%2=0 ∧ sample y c b n%2=0 := by
  by_contra! h
  have hb := Nat.zero_lt_of_lt cb
  have oa' : (a:ℤ)%2=1 := by exact_mod_cast oa
  have oc' : (c:ℤ)%2=1 := by exact_mod_cast oc
  have complement (n : ℕ) : sample x a b n%2+sample y c b n%2=1 := by
    have r := h n
    have s := h (n+b)
    rw [sample_shift x a b n hb,sample_shift y c b n hb] at s
    omega
  have constant (n : ℕ) : sample x a b n-sample y c b n=sample x a b 0-sample y c b 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have ha := sample_step x a b n (ac.trans cb)
      have hc := sample_step y c b n cb
      have u := complement n
      have v := complement (n+1)
      omega
  have first := constant b
  have f := sample_shift x a b 0 hb
  have g := sample_shift y c b 0 hb
  simp only [zero_add] at f g
  omega

private theorem sample_safe {x : ℝ} {a b n : ℕ} (h : sample x a b n%2=0) :
    Safe (1/4) (x+(a:ℝ)*n/(2*b)) := by
  apply level_safe
  simpa only [halfLevel,sample,show 2*(x+(a:ℝ)*n/(2*b))-1/2=2*x-1/2+(a:ℝ)*n/b by ring] using h

def Trio (a b c : ℕ) : Prop := ∀ x y z : ℝ,∃ t : ℝ,
  Safe (1/4) (x+(a:ℝ)*t) ∧ Safe (1/4) (y+(b:ℝ)*t) ∧ Safe (1/4) (z+(c:ℝ)*t)

private theorem odd_slow (a b c : ℕ) (ab : a<b) (bc : b<c) (oa : a%2=1) (ob : b%2=1) : Trio a b c := by
  intro x y z
  have hc : (c:ℝ)≠0 := by exact_mod_cast (Nat.zero_lt_of_lt bc).ne'
  let τ : ℝ := (1/4-z)/c
  obtain ⟨n,hn,hm⟩ := two_odd_grid a b c ab bc oa ob (x+a*τ) (y+b*τ)
  refine ⟨τ+(n:ℝ)/(2*c),?_,?_,?_⟩
  · convert sample_safe hn using 1 <;> ring
  · convert sample_safe hm using 1 <;> ring
  · convert endpoint (n:ℤ) using 1;dsimp [τ];push_cast;field_simp;ring

/-- Pin a runner at a quarter point, hit the slower even runner, and then flip the odd runner. -/
private theorem mixed (a b c : ℕ) (ha : 0<a) (ab : a<b) (ea : a%2=0) (oc : c%2=1) : Trio a b c := by
  intro x y z
  have bp : (0:ℝ)<b := by exact_mod_cast (Nat.zero_lt_of_lt ab)
  have ap : (0:ℝ)<a := by exact_mod_cast ha
  let τ : ℝ := (1/4-y)/b
  let δ : ℝ := (a:ℝ)/(2*b)
  have dpos : 0<δ := by dsimp [δ];positivity
  have dsmall : δ≤1/2 := by
    dsimp [δ];apply (div_le_iff₀ (by positivity : (0:ℝ)<2*b)).mpr
    have e : (a:ℝ)<b := by exact_mod_cast ab
    linarith
  let f := (1/4-(x+a*τ))/δ
  let k : ℤ := ⌈f⌉
  let t : ℝ := τ+(k:ℝ)/(2*b)
  have fv : f*δ=1/4-(x+a*τ) := div_mul_cancel₀ _ dpos.ne'
  have bot := mul_le_mul_of_nonneg_right (Int.le_ceil f) dpos.le
  have top := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one f) dpos
  rw [add_mul,one_mul,fv] at top
  rw [fv] at bot
  have shift : x+(a:ℝ)*t=x+a*τ+(k:ℝ)*δ := by dsimp [t,δ];ring
  have left : Safe (1/4) (x+(a:ℝ)*t) := by
    rw [shift];refine ⟨0,?_,?_⟩ <;> push_cast <;> dsimp [k] <;> linarith
  have middle : y+(b:ℝ)*t=1/4+(k:ℝ)/2 := by dsimp [t,τ];field_simp;ring
  rcases flip (z+(c:ℝ)*t) c oc with right|right
  · exact ⟨t,left,middle ▸ endpoint k,right⟩
  · refine ⟨t+1/2,?_,?_,?_⟩
    · have half : (a:ℝ)/2=(((a/2:ℕ):ℤ):ℝ) := by
        have n : 2*(a/2)=a := by omega
        have cast := congrArg (fun j : ℕ => (j:ℝ)) n
        rw [Int.cast_natCast];push_cast at cast;linarith
      rw [show x+(a:ℝ)*(t+1/2)=x+a*t+a/2 by ring,half]
      exact safe_add_int left _
    · rw [show y+(b:ℝ)*(t+1/2)=y+b*t+b/2 by ring,middle]
      convert endpoint (k+(b:ℤ)) using 1;push_cast;ring
    · convert right using 1;ring

private theorem sorted_trio (maxV : ℕ) : ∀ a b c : ℕ,c=maxV → 0<a → a<b → b<c → Trio a b c := by
  induction maxV using Nat.strong_induction_on with
  | ind n ih =>
    intro a b c hc ap ab bc
    by_cases oa : a%2=1
    · by_cases ob : b%2=1
      · exact odd_slow a b c ab bc oa ob
      · intro x y z
        obtain ⟨t,hb,hc,ha⟩ := mixed b c a (Nat.zero_lt_of_lt ab) bc (by omega) oa y z x
        exact ⟨t,ha,hb,hc⟩
    · by_cases ob : b%2=1
      · intro x y z
        obtain ⟨t,ha,hc,hb⟩ := mixed a c b ap (ab.trans bc) (by omega) ob x z y
        exact ⟨t,ha,hb,hc⟩
      · by_cases oc : c%2=1
        · exact mixed a b c ap ab (by omega) oc
        · intro x y z
          obtain ⟨t,ha,hb,hh⟩ := ih (c/2) (by omega) (a/2) (b/2) (c/2) rfl
            (by omega) (by omega) (by omega) x y z
          have factor (i : ℕ) (he : i%2≠1) : (i:ℝ)*(t/2)=((i/2:ℕ):ℝ)*t := by
            have d : i=2*(i/2) := by omega
            have cast := congrArg (fun j : ℕ => (j:ℝ)) d
            push_cast at cast
            linear_combination t/2*cast
          exact ⟨t/2,by rwa [factor a oa],by rwa [factor b ob],by rwa [factor c oc]⟩

end
end ThreeProof

theorem all_three_speeds : ThreeSpeed := by
  intro w inj pos s
  let e := Tuple.sort w
  let v := w ∘ e
  have inc : StrictMono v := (Tuple.monotone_sort w).strictMono_of_injective (inj.comp e.injective)
  obtain ⟨t,h0,h1,h2⟩ := ThreeProof.sorted_trio (v 2) (v 0) (v 1) (v 2) rfl (pos _)
    (inc (by decide : (0:Fin 3)<1)) (inc (by decide : (1:Fin 3)<2)) (s (e 0)) (s (e 1)) (s (e 2))
  refine ⟨t,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
end Shifted
