module
public import Shifted.ResidueShapes
public import Shifted.Cert

@[expose] public section
namespace Shifted.Shape

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving Inhabited, BEq

def Row.get (x : Row) (i : Fin 5) := fiveTuple x.a x.b x.c x.d x.e i
def row (f : Fin 5 → ℕ) : Row := ⟨f 0,f 1,f 2,f 3,f 4⟩
@[simp] theorem row_get (f : Fin 5 → ℕ) (i : Fin 5) : (row f).get i=f i := by fin_cases i <;> rfl

def compareSwap (x : Row) (i j : Fin 5) : Row := if x.get i≤x.get j then x else row (x.get ∘ Equiv.swap i j)

def network : List (Fin 5 × Fin 5) := [(0,3),(1,4),(0,2),(1,3),(0,1),(2,4),(1,2),(3,4),(2,3)]

def sorted (f : Fin 5 → ℕ) := network.foldl (fun x ij => compareSwap x ij.1 ij.2) (row f)

theorem reordered (f : Fin 5 → ℕ) : ∃ e : Fin 5 ≃ Fin 5, (sorted f).get=f ∘ e := by
  have step (L : List (Fin 5 × Fin 5)) (x : Row) :
      ∃ e : Fin 5 ≃ Fin 5, (L.foldl (fun x ij => compareSwap x ij.1 ij.2) x).get=x.get ∘ e := by
    induction L generalizing x with
    | nil => exact ⟨Equiv.refl _,rfl⟩
    | cons ij L ih =>
      obtain ⟨e,h⟩ := ih (compareSwap x ij.1 ij.2)
      by_cases le : x.get ij.1≤x.get ij.2
      · exact ⟨e,by simpa [compareSwap,le] using h⟩
      · refine ⟨e.trans (Equiv.swap ij.1 ij.2),?_⟩
        funext k
        simpa [compareSwap,le] using congrFun h k
  obtain ⟨e,h⟩ := step network (row f)
  exact ⟨e,by funext k;simpa [sorted] using congrFun h k⟩

def pack (x : Row) : ℕ := x.a+64*x.b+4096*x.c+262144*x.d+16777216*x.e

def key (f : Fin 5 → ℕ) : ℕ := pack (sorted f)

theorem unpack (x : Row) (small : ∀ i, x.get i<64) (i : Fin 5) : pack x/64^i.val%64=x.get i := by
  have h0 := small 0;have h1 := small 1;have h2 := small 2;have h3 := small 3;have h4 := small 4
  change x.a<64 at h0;change x.b<64 at h1;change x.c<64 at h2;change x.d<64 at h3;change x.e<64 at h4
  fin_cases i <;> simp [pack,Row.get,fiveTuple] <;> omega

theorem unsigned_small {p : ℕ} (hp : p<128) (x : ℕ) : unsigned p x<64 := by
  unfold unsigned
  omega

theorem match_of_key {f g : Fin 5 → ℕ} (hf : ∀ i, f i<64) (hg : ∀ i,g i<64)
    (same : key f=key g) : ∃ e : Fin 5 ≃ Fin 5, ∀ i, f (e i)=g i := by
  obtain ⟨l,hl⟩ := reordered f
  obtain ⟨r,hr⟩ := reordered g
  have left (i) : (sorted f).get i<64 := by rw [hl];exact hf _
  have right (i) : (sorted g).get i<64 := by rw [hr];exact hg _
  refine ⟨r.symm.trans l,fun i => ?_⟩
  have eq := congrArg (fun n : ℕ => n/64^(r.symm i).val%64) same
  simp only [key,unpack _ left,unpack _ right] at eq
  simpa [hl,hr] using eq

def KeyWorks (p n : ℕ) := ∀ v : Fin 5 → ℕ, StrictMono v → (∀ i,0<v i) →
  (∃ i,¬p ∣ v i) → key (fun i => unsigned p (v i))=n → Good v

theorem key_works {p : ℕ} (small : p<128) {f : Fin 5 → ℕ} (bounded : ∀i,f i<64)
    (works : Works p f) : KeyWorks p (key f) := by
  intro v mono pos nonzero eq
  exact works v mono pos nonzero (match_of_key (fun _ => unsigned_small small _) bounded eq)

end Shifted.Shape
