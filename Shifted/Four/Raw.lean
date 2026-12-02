module
public import Shifted.Four.Sieve
@[expose] public section
namespace Shifted.Four.Raw
def entries : Sieve.Classes := (((include_str "Raw.data").splitOn " ").map fun s => let n := s.toNat?.getD 0; (n/16777216,n%16777216)).toArray
end Shifted.Four.Raw
