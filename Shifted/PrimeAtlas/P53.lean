module
public import Shifted.AtlasIndex
public import Shifted.NativeAtlas.P53B000
public import Shifted.NativeAtlas.P53B001
public import Shifted.NativeAtlas.P53B002
public import Shifted.NativeAtlas.P53B003
public import Shifted.NativeAtlas.P53B004
public import Shifted.NativeAtlas.P53B005
public import Shifted.NativeAtlas.P53B006
public import Shifted.NativeAtlas.P53B007
public import Shifted.NativeAtlas.P53B008
public import Shifted.NativeAtlas.P53B009
public import Shifted.NativeAtlas.P53B010
public import Shifted.NativeAtlas.P53B011
public import Shifted.NativeAtlas.P53B012
public import Shifted.NativeAtlas.P53B013
public import Shifted.NativeAtlas.P53B014
public import Shifted.NativeAtlas.P53B015
public import Shifted.NativeAtlas.P53B016
public import Shifted.NativeAtlas.P53B017
public import Shifted.NativeAtlas.P53B018
public import Shifted.NativeAtlas.P53B019
public import Shifted.NativeAtlas.P53B020
public import Shifted.NativeAtlas.P53B021
public import Shifted.NativeAtlas.P53B022
public import Shifted.NativeAtlas.P53B023
public import Shifted.NativeAtlas.P53B024
public import Shifted.NativeAtlas.P53B025
public import Shifted.NativeAtlas.P53B026
public import Shifted.NativeAtlas.P53B027
public import Shifted.MinorAtlas.P53B000
public import Shifted.MinorAtlas.P53B001
public import Shifted.MinorAtlas.P53B002
public import Shifted.MinorAtlas.P53B003
@[expose] public section
namespace Shifted.PrimeAtlas.P53
set_option maxRecDepth 8000
set_option maxHeartbeats 0
def blocks : List (AtlasIndex.Block 53) := [
  AtlasIndex.of_full NativeAtlas.P53B000.codes (fun _ h => NativeAtlas.P53B000.grid h),
  AtlasIndex.of_full NativeAtlas.P53B001.codes (fun _ h => NativeAtlas.P53B001.grid h),
  AtlasIndex.of_full NativeAtlas.P53B002.codes (fun _ h => NativeAtlas.P53B002.grid h),
  AtlasIndex.of_full NativeAtlas.P53B003.codes (fun _ h => NativeAtlas.P53B003.grid h),
  AtlasIndex.of_full NativeAtlas.P53B004.codes (fun _ h => NativeAtlas.P53B004.grid h),
  AtlasIndex.of_full NativeAtlas.P53B005.codes (fun _ h => NativeAtlas.P53B005.grid h),
  AtlasIndex.of_full NativeAtlas.P53B006.codes (fun _ h => NativeAtlas.P53B006.grid h),
  AtlasIndex.of_full NativeAtlas.P53B007.codes (fun _ h => NativeAtlas.P53B007.grid h),
  AtlasIndex.of_full NativeAtlas.P53B008.codes (fun _ h => NativeAtlas.P53B008.grid h),
  AtlasIndex.of_full NativeAtlas.P53B009.codes (fun _ h => NativeAtlas.P53B009.grid h),
  AtlasIndex.of_full NativeAtlas.P53B010.codes (fun _ h => NativeAtlas.P53B010.grid h),
  AtlasIndex.of_full NativeAtlas.P53B011.codes (fun _ h => NativeAtlas.P53B011.grid h),
  AtlasIndex.of_full NativeAtlas.P53B012.codes (fun _ h => NativeAtlas.P53B012.grid h),
  AtlasIndex.of_full NativeAtlas.P53B013.codes (fun _ h => NativeAtlas.P53B013.grid h),
  AtlasIndex.of_full NativeAtlas.P53B014.codes (fun _ h => NativeAtlas.P53B014.grid h),
  AtlasIndex.of_full NativeAtlas.P53B015.codes (fun _ h => NativeAtlas.P53B015.grid h),
  AtlasIndex.of_full NativeAtlas.P53B016.codes (fun _ h => NativeAtlas.P53B016.grid h),
  AtlasIndex.of_full NativeAtlas.P53B017.codes (fun _ h => NativeAtlas.P53B017.grid h),
  AtlasIndex.of_full NativeAtlas.P53B018.codes (fun _ h => NativeAtlas.P53B018.grid h),
  AtlasIndex.of_full NativeAtlas.P53B019.codes (fun _ h => NativeAtlas.P53B019.grid h),
  AtlasIndex.of_full NativeAtlas.P53B020.codes (fun _ h => NativeAtlas.P53B020.grid h),
  AtlasIndex.of_full NativeAtlas.P53B021.codes (fun _ h => NativeAtlas.P53B021.grid h),
  AtlasIndex.of_full NativeAtlas.P53B022.codes (fun _ h => NativeAtlas.P53B022.grid h),
  AtlasIndex.of_full NativeAtlas.P53B023.codes (fun _ h => NativeAtlas.P53B023.grid h),
  AtlasIndex.of_full NativeAtlas.P53B024.codes (fun _ h => NativeAtlas.P53B024.grid h),
  AtlasIndex.of_full NativeAtlas.P53B025.codes (fun _ h => NativeAtlas.P53B025.grid h),
  AtlasIndex.of_full NativeAtlas.P53B026.codes (fun _ h => NativeAtlas.P53B026.grid h),
  AtlasIndex.of_full NativeAtlas.P53B027.codes (fun _ h => NativeAtlas.P53B027.grid h),
  ⟨MinorAtlas.P53B000.codes,fun _ h => MinorAtlas.P53B000.grid h⟩,
  ⟨MinorAtlas.P53B001.codes,fun _ h => MinorAtlas.P53B001.grid h⟩,
  ⟨MinorAtlas.P53B002.codes,fun _ h => MinorAtlas.P53B002.grid h⟩,
  ⟨MinorAtlas.P53B003.codes,fun _ h => MinorAtlas.P53B003.grid h⟩]
end Shifted.PrimeAtlas.P53
