module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A26
def offsets : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1260,2416,3472,4433,5303,6087,6789,7414,7966,8450,8870,9231,9537,9793,10003,10172,10304,10404,10476,10525,10555,10571,10577]
def tags := (include_str "A26.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 26 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 26<b) (hc : b<c) (hd : c<d) (small : 26+b+c+d<180)
    (prim : Primitive ![26,b,c,d]) : Good ![26,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A26
