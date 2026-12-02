module
public import Shifted.AtlasIndex
public import Shifted.NativeAtlas.P47B000
public import Shifted.NativeAtlas.P47B001
public import Shifted.NativeAtlas.P47B002
public import Shifted.NativeAtlas.P47B003
public import Shifted.NativeAtlas.P47B004
public import Shifted.NativeAtlas.P47B005
public import Shifted.NativeAtlas.P47B006
public import Shifted.NativeAtlas.P47B007
public import Shifted.NativeAtlas.P47B008
public import Shifted.NativeAtlas.P47B009
public import Shifted.NativeAtlas.P47B010
public import Shifted.NativeAtlas.P47B011
public import Shifted.NativeAtlas.P47B012
public import Shifted.NativeAtlas.P47B013
public import Shifted.MinorAtlas.P47B000
public import Shifted.MinorAtlas.P47B001
public import Shifted.MinorAtlas.P47B002
@[expose] public section
namespace Shifted.PrimeAtlas.P47
set_option maxRecDepth 8000
set_option maxHeartbeats 0
def blocks : List (AtlasIndex.Block 47) := [
  AtlasIndex.of_full NativeAtlas.P47B000.codes (fun _ h => NativeAtlas.P47B000.grid h),
  AtlasIndex.of_full NativeAtlas.P47B001.codes (fun _ h => NativeAtlas.P47B001.grid h),
  AtlasIndex.of_full NativeAtlas.P47B002.codes (fun _ h => NativeAtlas.P47B002.grid h),
  AtlasIndex.of_full NativeAtlas.P47B003.codes (fun _ h => NativeAtlas.P47B003.grid h),
  AtlasIndex.of_full NativeAtlas.P47B004.codes (fun _ h => NativeAtlas.P47B004.grid h),
  AtlasIndex.of_full NativeAtlas.P47B005.codes (fun _ h => NativeAtlas.P47B005.grid h),
  AtlasIndex.of_full NativeAtlas.P47B006.codes (fun _ h => NativeAtlas.P47B006.grid h),
  AtlasIndex.of_full NativeAtlas.P47B007.codes (fun _ h => NativeAtlas.P47B007.grid h),
  AtlasIndex.of_full NativeAtlas.P47B008.codes (fun _ h => NativeAtlas.P47B008.grid h),
  AtlasIndex.of_full NativeAtlas.P47B009.codes (fun _ h => NativeAtlas.P47B009.grid h),
  AtlasIndex.of_full NativeAtlas.P47B010.codes (fun _ h => NativeAtlas.P47B010.grid h),
  AtlasIndex.of_full NativeAtlas.P47B011.codes (fun _ h => NativeAtlas.P47B011.grid h),
  AtlasIndex.of_full NativeAtlas.P47B012.codes (fun _ h => NativeAtlas.P47B012.grid h),
  AtlasIndex.of_full NativeAtlas.P47B013.codes (fun _ h => NativeAtlas.P47B013.grid h),
  ⟨MinorAtlas.P47B000.codes,fun _ h => MinorAtlas.P47B000.grid h⟩,
  ⟨MinorAtlas.P47B001.codes,fun _ h => MinorAtlas.P47B001.grid h⟩,
  ⟨MinorAtlas.P47B002.codes,fun _ h => MinorAtlas.P47B002.grid h⟩]
end Shifted.PrimeAtlas.P47
