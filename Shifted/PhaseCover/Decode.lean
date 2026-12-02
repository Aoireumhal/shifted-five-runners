module
public import Shifted.PhaseCover.Guards
@[expose] public section
namespace Shifted.PhaseCover

def decodeTerms : ℕ → List ℤ → List (ℕ × ℕ)
  | n+1,i::w::ts => (i.toNat,w.toNat)::decodeTerms n ts
  | _,_ => []

def decodeCerts : ℕ → List ℤ → List Evidence
  | n+1,d::c::z::rest => ⟨d.toNat,decodeTerms z.toNat rest,c.toNat⟩::decodeCerts n (rest.drop (2*z.toNat))
  | _,_ => []

def blank : Tree := .leaf [] []

def decodeLine (N : ℕ) (prev : Array Tree) (s : String) : Array Tree := Id.run do
  let nums := (s.splitOn " ").map (fun token => token.toInt?.getD 0)
  let body := nums.tail
  let row := body.take N
  let rest := body.drop N
  if nums.head?=some 0 then return prev.push (.leaf row (decodeCerts (N*N) rest))
  let p := prev[(rest[0]?.getD 0).toNat]?.getD blank
  let m := prev[(rest[1]?.getD 0).toNat]?.getD blank
  return prev.push (.split row p m)

def readTree (N : ℕ) (s : String) : Tree := (((s.splitOn "\n").filter (· != "")).foldl (decodeLine N) #[]).back?.getD blank
end Shifted.PhaseCover
