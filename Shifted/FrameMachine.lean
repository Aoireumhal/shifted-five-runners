module
public import Shifted.ScanMachine

@[expose] public section
namespace Shifted.Scan.Fast

structure Lookup where
  ids : Array Nat
  dictionary : Array (Array UInt64)

@[inline] def Lookup.row (L : Lookup) (i : Nat) : Array UInt64 :=
  (L.ids[i]?.bind (fun id => L.dictionary[id]?)).getD #[]

structure Frame where
  p : Nat
  residues : Array Nat
  d : Lookup
  e : Lookup

structure View where
  p : Nat
  pattern : Array UInt64

@[inline] def unsigned (p n : Nat) := min (n%p) (p-n%p)
@[inline] def rankThree (q a b c : Nat) := a+(q+1)*(b+(q+1)*c)

@[inline] def rankFour (a b c d : Nat) : Nat :=
  let l := min a b
  let h := max a b
  let l' := min c d
  let h' := max c d
  let A := min l l'
  let B := min (max l l') (min h h')
  let C := max (max l l') (min h h')
  let D := max h h'
  A+(B+1)*B/2+(C+2)*(C+1)*C/6+(D+3)*(D+2)*(D+1)*D/24

@[inline] def Frame.atD (F : Frame) (a b c : Nat) : View :=
  ⟨F.p,F.d.row (rankThree (F.p/2) F.residues[a]! F.residues[b]! F.residues[c]!)⟩

@[inline] def Frame.atE (F : Frame) (a b c d : Nat) : View :=
  ⟨F.p,F.e.row (rankFour F.residues[a]! F.residues[b]! F.residues[c]! F.residues[d]!)⟩

@[inline] def View.word (v : View) (base : Nat) := v.pattern[base%v.p]?.getD 0

def intersection (base : Nat) : List View → UInt64 → UInt64
  | [], current => current
  | v::vs, current => if current==0 then 0 else intersection base vs (current &&& v.word base)

def dGate (frames : List Frame) (a b c : Nat) : Nat → UInt64 :=
  let views := frames.map (fun f => f.atD a b c)
  fun base => intersection base views (0xffffffffffffffff : UInt64)

def eGate (frames : List Frame) (a b c d : Nat) : Nat → UInt64 :=
  let views := frames.map (fun f => f.atE a b c d)
  fun base => intersection base views (0xffffffffffffffff : UInt64)

end Shifted.Scan.Fast
