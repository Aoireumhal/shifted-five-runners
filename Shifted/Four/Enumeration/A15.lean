module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A15
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3306,6442,9412,12221,14873,17373,19725,21934,24004,25940,27746,29427,30987,32431,33763,34988,36110,37134,38064,38905,39661,40337,40937,41466,41928,42328,42670,42959,43199,43395,43551,43672,43762,43826,43868,43893,43905]
def tags := (include_str "A15.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 15 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 15<b) (hc : b<c) (hd : c<d) (small : 15+b+c+d<180)
    (prim : Primitive ![15,b,c,d]) : Good ![15,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A15
