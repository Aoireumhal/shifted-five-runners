module
public import Shifted.Expansion
public import Shifted.CensusArithmetic
public import Shifted.ScanSound

@[expose] public section
namespace Shifted.Scan
open Shape AtlasIndex

structure Compressed where
  size : ℕ
  width : ℕ
  dictionary : Array ℕ
  pages : Array ℕ

def Compressed.id (c : Compressed) (i : ℕ) := ((c.pages[i/128]! >>> (c.width*(i%128))) % 2^c.width)

def Compressed.get (c : Compressed) (i : ℕ) : ℕ := c.dictionary[c.id i]?.getD 0

def Compressed.expand (c : Compressed) : Array ℕ := ((List.range c.size).map c.get).toArray

def reduced (T : Array ℕ) (a b c d : ℕ) : ℕ := T[rank4 a b c d]?.getD 0

def verifies (p : ℕ) (T : Array ℕ) (S : Std.HashSet ℕ) : Bool :=
  let n := p/2
  through 0 n fun a => through a n fun b => through b n fun c => through c n fun d =>
    let mask := reduced T a b c d
    through 0 n fun e => mask.testBit e || S.contains (Shape.key (Shape.Row.get ⟨a,b,c,d,e⟩))

theorem verified_shape (four : FourSpeed) {p : ℕ} (hp : 1<p) (small : p<128)
    (bs : List (Block p)) {T : Array ℕ} (ok : verifies p T (Shape.table p bs)=true)
    {a b c d e : ℕ} (ab : a≤b) (bc : b≤c) (cd : c≤d) (dn : d≤p/2) (en : e≤p/2)
    (no : (reduced T a b c d).testBit e=false) : Works p (Shape.Row.get ⟨a,b,c,d,e⟩) := by
  have ya := through_sound ok (Nat.zero_le a) (by omega)
  have yb := through_sound ya ab (by omega)
  have yc := through_sound yb bc (by omega)
  have yd := through_sound yc cd dn
  have ye := through_sound yd (Nat.zero_le e) en
  have mem : Shape.key (Shape.Row.get ⟨a,b,c,d,e⟩) ∈ Shape.table p bs := by simpa [no] using ye
  apply table_sound four hp small bs _ mem _ _ rfl
  intro i
  fin_cases i <;> simp [Shape.Row.get,fiveTuple] <;> omega

def un(unsignedRow : ℕ → ℕ) (a b c d e : ℕ) := Shape.Row.get ⟨unsignedRow a,unsignedRow b,unsignedRow c,unsignedRow d,unsignedRow e⟩

def maskFor (p : ℕ) (T : Array ℕ) (a b c d : ℕ) : ℕ :=
  let w := quartet (unsigned p a) (unsigned p b) (unsigned p c) (unsigned p d) 0
  reduced T w.a w.b w.c w.d

theorem unsigned_half (p x : ℕ) : unsigned p x≤p/2 := by unfold unsigned;omega

theorem bad_bit (four : FourSpeed) {p : ℕ} (hp : 1<p) (small : p<128) (bs : List (Block p)) {T : Array ℕ}
    (ok : verifies p T (Shape.table p bs)=true) (v : Fin 5 → ℕ) (mono : StrictMono v) (pos : ∀i,0<v i)
    (prim : Primitive v) (bad : ¬Good v) :
    (maskFor p T (v 0) (v 1) (v 2) (v 3)).testBit (unsigned p (v 4))=true := by
  let x (i : Fin 5) := unsigned p (v i)
  let w := quartet (x 0) (x 1) (x 2) (x 3) (x 4)
  have eq : maskFor p T (v 0) (v 1) (v 2) (v 3)=reduced T w.a w.b w.c w.d := rfl
  rw [eq]
  by_contra! no
  have ordered := quartet_sorted (x 0) (x 1) (x 2) (x 3) (x 4)
  have dn := quartet_bound (x 4) (unsigned_half p (v 0)) (unsigned_half p (v 1)) (unsigned_half p (v 2)) (unsigned_half p (v 3))
  have wk : Works p w.get := verified_shape four hp small bs ok ordered.1 ordered.2.1 ordered.2.2 dn (unsigned_half p (v 4)) (Bool.eq_false_iff.mpr no)
  obtain ⟨σ,hσ⟩ := quartet_perm (x 0) (x 1) (x 2) (x 3) (x 4)
  have first : (⟨x 0,x 1,x 2,x 3,x 4⟩ : Row).get = x := by funext i;fin_cases i <;> rfl
  have nonzero : ∃ i, ¬p ∣ v i := by by_contra! h;exact (by omega : p≠1) (prim p h)
  exact bad (wk v mono pos nonzero ⟨σ,fun i => by simpa only [first] using hσ i⟩)

end Shifted.Scan
