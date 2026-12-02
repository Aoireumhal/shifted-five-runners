module
public import Shifted.Four.Raw
public meta import Shifted.Four.Raw
@[expose] public section
namespace Shifted.Four.Enumeration.A03
def offsets : Array ℕ := #[0,0,0,0,0,6642,13042,19204,25133,30833,36309,41565,46606,51436,56060,60482,64707,68739,72583,76243,79724,83030,86166,89136,91945,94597,97097,99449,101658,103728,105664,107470,109151,110711,112155,113487,114712,115834,116858,117788,118629,119385,120061,120661,121190,121652,122052,122394,122683,122923,123119,123275,123396,123486,123550,123592,123617,123629]
def tags := (include_str "A03.data").toUTF8
theorem checked : Sieve.inspect Raw.entries 3 offsets tags=true := by native_decide
theorem good (known : Sieve.Certified Raw.entries) (b c d : ℕ) (hb : 3<b) (hc : b<c) (hd : c<d) (small : 3+b+c+d<180)
    (prim : Primitive ![3,b,c,d]) : Good ![3,b,c,d] := Sieve.inspected known _ _ _ _ hb hc hd small offsets tags checked prim
end Shifted.Four.Enumeration.A03
