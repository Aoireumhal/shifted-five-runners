module
public import Shifted.Frames
public import Shifted.RegistryData
public import Shifted.Prefixes.P89
public import Shifted.Prefixes.P83
public import Shifted.Prefixes.P79
public import Shifted.Prefixes.P71
public import Shifted.Prefixes.P73
public import Shifted.Prefixes.P67
public import Shifted.Prefixes.P59
public import Shifted.Prefixes.P61
public import Shifted.Prefixes.P53
public import Shifted.Prefixes.P47
@[expose] public section
namespace Shifted.Scan.Instance

def frames : List Fast.Frame := [
  FrameFor 89 Tables.P89.source Prefixes.P89.source,
  FrameFor 83 Tables.P83.source Prefixes.P83.source,
  FrameFor 79 Tables.P79.source Prefixes.P79.source,
  FrameFor 71 Tables.P71.source Prefixes.P71.source,
  FrameFor 73 Tables.P73.source Prefixes.P73.source,
  FrameFor 67 Tables.P67.source Prefixes.P67.source,
  FrameFor 59 Tables.P59.source Prefixes.P59.source,
  FrameFor 61 Tables.P61.source Prefixes.P61.source,
  FrameFor 53 Tables.P53.source Prefixes.P53.source,
  FrameFor 47 Tables.P47.source Prefixes.P47.source]

def checkA (a : ℕ) : Bool := stratum 2699 a (Fast.dGate frames) (Fast.eGate frames) Registry.accept

def checkAll := through 1 537 checkA

end Shifted.Scan.Instance
