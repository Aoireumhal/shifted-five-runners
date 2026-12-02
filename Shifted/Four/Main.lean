module
public import Shifted.Four.Normalize
public import Shifted.Four.AtlasCases
public meta import Shifted.Four.AtlasCases
public meta import Shifted.Four.Raw
public import Shifted.Four.Enumeration.A01
public import Shifted.Four.Enumeration.A02
public import Shifted.Four.Enumeration.A03
public import Shifted.Four.Enumeration.A04
public import Shifted.Four.Enumeration.A05
public import Shifted.Four.Enumeration.A06
public import Shifted.Four.Enumeration.A07
public import Shifted.Four.Enumeration.A08
public import Shifted.Four.Enumeration.A09
public import Shifted.Four.Enumeration.A10
public import Shifted.Four.Enumeration.A11
public import Shifted.Four.Enumeration.A12
public import Shifted.Four.Enumeration.A13
public import Shifted.Four.Enumeration.A14
public import Shifted.Four.Enumeration.A15
public import Shifted.Four.Enumeration.A16
public import Shifted.Four.Enumeration.A17
public import Shifted.Four.Enumeration.A18
public import Shifted.Four.Enumeration.A19
public import Shifted.Four.Enumeration.A20
public import Shifted.Four.Enumeration.A21
public import Shifted.Four.Enumeration.A22
public import Shifted.Four.Enumeration.A23
public import Shifted.Four.Enumeration.A24
public import Shifted.Four.Enumeration.A25
public import Shifted.Four.Enumeration.A26
public import Shifted.Four.Enumeration.A27
public import Shifted.Four.Enumeration.A28
public import Shifted.Four.Enumeration.A29
public import Shifted.Four.Enumeration.A30
public import Shifted.Four.Enumeration.A31
public import Shifted.Four.Enumeration.A32
public import Shifted.Four.Enumeration.A33
public import Shifted.Four.Enumeration.A34
public import Shifted.Four.Enumeration.A35
public import Shifted.Four.Enumeration.A36
public import Shifted.Four.Enumeration.A37
public import Shifted.Four.Enumeration.A38
public import Shifted.Four.Enumeration.A39
public import Shifted.Four.Enumeration.A40
public import Shifted.Four.Enumeration.A41
public import Shifted.Four.Enumeration.A42
public import Shifted.Four.Enumeration.A43
@[expose] public section
namespace Shifted.Four
set_option maxHeartbeats 0

theorem raw_good : Sieve.Certified Raw.entries := by
  have same : Raw.entries=Atlas.entries := by native_decide
  rw [same];exact Atlas.entries_good

theorem all_bounded : SmallVerified := by
  intro a b c d ha ab bc cd cap primitive
  have upper : a≤43 := by omega
  have choices : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 ∨ a=25 ∨ a=26 ∨ a=27 ∨ a=28 ∨ a=29 ∨ a=30 ∨ a=31 ∨ a=32 ∨ a=33 ∨ a=34 ∨ a=35 ∨ a=36 ∨ a=37 ∨ a=38 ∨ a=39 ∨ a=40 ∨ a=41 ∨ a=42 ∨ a=43 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Enumeration.A01.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A02.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A03.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A04.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A05.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A06.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A07.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A08.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A09.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A10.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A11.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A12.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A13.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A14.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A15.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A16.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A17.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A18.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A19.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A20.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A21.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A22.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A23.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A24.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A25.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A26.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A27.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A28.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A29.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A30.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A31.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A32.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A33.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A34.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A35.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A36.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A37.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A38.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A39.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A40.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A41.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A42.good raw_good b c d ab bc cd cap primitive
  · exact Enumeration.A43.good raw_good b c d ab bc cd cap primitive

theorem all_four_speeds : FourSpeed := four_of_small all_bounded
end Shifted.Four
