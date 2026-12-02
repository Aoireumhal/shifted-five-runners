module
public import Shifted.Cyclic
public import Shifted.FrameMachine

@[expose] public section
namespace Shifted.Scan
open Shape AtlasIndex

def fastLookup (x : WindowTable) : Fast.Lookup := ⟨x.ids,x.dictionary⟩

def FrameFor (p : ℕ) (E D : Compressed) : Fast.Frame :=
  ⟨p,((List.range 2700).map (unsigned p)).toArray,fastLookup (D.windows p),fastLookup (E.windows p)⟩

def FrameSound (F : Fast.Frame) : Prop := ∀ v : Fin 5 → ℕ, StrictMono v → (∀ i,0<v i) → Primitive v → ¬Good v →
  (∀i,v i<2700) →
  (∀ base,base≤v 3 → v 3<base+64 → ((F.atD (v 0) (v 1) (v 2)).word base).toNat.testBit (v 3-base)=true) ∧
  (∀ base,base≤v 4 → v 4<base+64 → ((F.atE (v 0) (v 1) (v 2) (v 3)).word base).toNat.testBit (v 4-base)=true)

theorem frame_sound (four : FourSpeed) {p : ℕ} (hp : 1<p) (small : p<128) (E D : Compressed)
    (bs : List (Block p)) (complete : verifies p E.expand (table p bs)=true)
    (prefixGood : verifiesPrefix p E.expand D.expand=true) : FrameSound (FrameFor p E D) := by
  intro v mono pos prim bad height
  have b := bad_bit four hp small bs complete v mono pos prim bad
  have nonzero : maskFor p E.expand (v 0) (v 1) (v 2) (v 3)≠0 := by intro z;simp [z] at b
  have db := prefix_bit prefixGood _ _ _ _ nonzero
  have get (i : Fin 5) : (FrameFor p E D).residues[v i]! = unsigned p (v i) := by simp [FrameFor,height]
  constructor
  · intro base lo hi
    have bit := expanded_window (by omega : 0<p) D lo hi db
    simp only [Fast.Frame.atD,Fast.View.word]
    rw [get 0,get 1,get 2]
    exact bit
  · intro base lo hi
    have bit := expanded_window (by omega : 0<p) E lo hi b
    simp only [Fast.Frame.atE,Fast.View.word]
    rw [get 0,get 1,get 2,get 3]
    exact bit

theorem intersect_bit (views : List Fast.View) {n base : ℕ} (w : UInt64)
    (seed : w.toNat.testBit n=true) (each : ∀ x∈views,(x.word base).toNat.testBit n=true) :
    (Fast.intersection base views w).toNat.testBit n=true := by
  induction views generalizing w with
  | nil => exact seed
  | cons x xs ih =>
    have ne : w≠0 := by intro eq;simp [eq] at seed
    simp only [Fast.intersection,beq_iff_eq,ne,ite_false]
    apply ih _ _ (fun y hy => each y (List.mem_cons_of_mem _ hy))
    simp [UInt64.toNat_and,Nat.testBit_and,seed,each x List.mem_cons_self]

theorem gates_sound (frames : List Fast.Frame) (all : ∀ f∈frames, FrameSound f)
    (v : Fin 5 → ℕ) (mono : StrictMono v) (pos : ∀i,0<v i) (prim : Primitive v) (bad : ¬Good v) (height : ∀i,v i<2700) :
    (∀ base,base≤v 3 → v 3<base+64 → (Fast.dGate frames (v 0) (v 1) (v 2) base).toNat.testBit (v 3-base)=true) ∧
    (∀ base,base≤v 4 → v 4<base+64 → (Fast.eGate frames (v 0) (v 1) (v 2) (v 3) base).toNat.testBit (v 4-base)=true) := by
  have one {k : ℕ} (lt : k<64) : (0xffffffffffffffff : UInt64).toNat.testBit k=true := by
    change (2^64-1).testBit k=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true lt
  constructor <;> intro base lo hi <;> apply intersect_bit _ _ (one (by omega))
  · intro view mem
    obtain ⟨f,h,rfl⟩ := List.mem_map.mp mem
    exact (all f h v mono pos prim bad height).1 _ lo hi
  · intro view mem
    obtain ⟨f,h,rfl⟩ := List.mem_map.mp mem
    exact (all f h v mono pos prim bad height).2 _ lo hi

end Shifted.Scan
