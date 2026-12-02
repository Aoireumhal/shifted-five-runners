module
public import Shifted.Four.Mask
@[expose] public section
namespace Shifted.Four.Atlas
open MaskGrid

def decode (z : ℕ) : Fin 4 → ℕ := ![1,z/16384%128,z/128%128,z%128]

def cache (p : ℕ) := ((List.range p).map (table p)).toArray

def cachedPass (p : ℕ) (t : Array (List ℕ)) (seed code : ℕ) : Bool :=
  let w := decode code
  decide (w 1<p ∧ w 2<p ∧ w 3<p) &&
    (t[w 1]?.getD []).all (fun a => (t[w 2]?.getD []).all (fun b => (t[w 3]?.getD []).all
      (fun c => (seed &&& a &&& b &&& c) != 0)))

def blockOK (p : ℕ) (rows : List ℕ) := rows.all (cachedPass p (cache p) (rowMask p 1 0))

theorem grid_of_block {p z : ℕ} (hp : 0<p) {rows : List ℕ} (h : blockOK p rows=true) (hz : z∈rows) :
    GridOn (decode z) p (fun _ => True) := by
  have ch := List.all_eq_true.mp h z hz
  simp only [cachedPass,Bool.and_eq_true,decide_eq_true_eq] at ch
  have lookup (j : ℕ) (hj : j<p) : (cache p)[j]?.getD []=table p j := by simp [cache,hj]
  rw [lookup _ ch.1.1,lookup _ ch.1.2.1,lookup _ ch.1.2.2] at ch
  have pass : passes p (decode z)=true := ch.2
  apply gridOn_of_normalized _ _ 0 _ 1 (by simp [decode])
  intro b hb
  obtain ⟨k,hk⟩ := sound_normalized hp pass b hb
  exact ⟨k,fun i _ => hk i⟩
end Shifted.Four.Atlas
