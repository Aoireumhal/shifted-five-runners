module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A18
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2652,5152,7504,9713,11783,13719,15525,17206,18766,20210,21542,22767,23889,24913,25843,26684,27440,28116,28716,29245,29707,30107,30449,30738,30978,31174,31330,31451,31541,31605,31647,31672,31684]
def tags := (include_str "A18.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 18 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 18<b) (hc : b<c) (hd : c<d) (small : 18+b+c+d<180)
    (prim : Primitive ![18,b,c,d]) : Good ![18,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A18
