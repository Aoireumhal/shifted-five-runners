module
public import Shifted.Four.Atlas
public meta import Shifted.Four.Atlas
@[expose] public section
namespace Shifted.Four.Atlas.P29
def rows : List ℕ := [33160,33162,33164,33165,33166,33287,33288,33289,33290,33291,33292,33293,33414,33416,33417,33418,33419,33420,33421,33546,33547,33549,33674,33675,33676,33677,33803,33804,33932,33933,34317,49799,49801,50057,50060,50188,66183,66189,66313,66317]
theorem checked : blockOK 29 rows=true := by native_decide
end Shifted.Four.Atlas.P29
