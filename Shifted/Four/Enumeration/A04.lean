module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A04
def offsets : Array ℕ := #[0,0,0,0,0,0,6320,12404,18256,23881,29283,34467,39437,44198,48754,53110,57270,61239,65021,68621,72043,75292,78372,81288,84044,86645,89095,91399,93561,95586,97478,99242,100882,102403,103809,105105,106295,107384,108376,109276,110088,110817,111467,112043,112549,112990,113370,113694,113966,114191,114373,114517,114627,114708,114764,114800,114820,114829]
def tags := (include_str "A04.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 4 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 4<b) (hc : b<c) (hd : c<d) (small : 4+b+c+d<180)
    (prim : Primitive ![4,b,c,d]) : Good ![4,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A04
