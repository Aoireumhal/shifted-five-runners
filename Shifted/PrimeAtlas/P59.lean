module
public import Shifted.AtlasIndex
public import Shifted.NativeAtlas.P59B000
public import Shifted.NativeAtlas.P59B001
public import Shifted.NativeAtlas.P59B002
public import Shifted.NativeAtlas.P59B003
public import Shifted.NativeAtlas.P59B004
public import Shifted.NativeAtlas.P59B005
public import Shifted.NativeAtlas.P59B006
public import Shifted.NativeAtlas.P59B007
public import Shifted.NativeAtlas.P59B008
public import Shifted.NativeAtlas.P59B009
public import Shifted.NativeAtlas.P59B010
public import Shifted.NativeAtlas.P59B011
public import Shifted.NativeAtlas.P59B012
public import Shifted.NativeAtlas.P59B013
public import Shifted.NativeAtlas.P59B014
public import Shifted.NativeAtlas.P59B015
public import Shifted.NativeAtlas.P59B016
public import Shifted.NativeAtlas.P59B017
public import Shifted.NativeAtlas.P59B018
public import Shifted.NativeAtlas.P59B019
public import Shifted.NativeAtlas.P59B020
public import Shifted.NativeAtlas.P59B021
public import Shifted.NativeAtlas.P59B022
public import Shifted.NativeAtlas.P59B023
public import Shifted.NativeAtlas.P59B024
public import Shifted.NativeAtlas.P59B025
public import Shifted.NativeAtlas.P59B026
public import Shifted.NativeAtlas.P59B027
public import Shifted.NativeAtlas.P59B028
public import Shifted.NativeAtlas.P59B029
public import Shifted.NativeAtlas.P59B030
public import Shifted.NativeAtlas.P59B031
public import Shifted.NativeAtlas.P59B032
public import Shifted.NativeAtlas.P59B033
public import Shifted.NativeAtlas.P59B034
public import Shifted.NativeAtlas.P59B035
public import Shifted.NativeAtlas.P59B036
public import Shifted.NativeAtlas.P59B037
public import Shifted.NativeAtlas.P59B038
public import Shifted.NativeAtlas.P59B039
public import Shifted.NativeAtlas.P59B040
public import Shifted.NativeAtlas.P59B041
public import Shifted.NativeAtlas.P59B042
public import Shifted.NativeAtlas.P59B043
public import Shifted.NativeAtlas.P59B044
public import Shifted.NativeAtlas.P59B045
public import Shifted.NativeAtlas.P59B046
public import Shifted.NativeAtlas.P59B047
public import Shifted.MinorAtlas.P59B000
public import Shifted.MinorAtlas.P59B001
public import Shifted.MinorAtlas.P59B002
public import Shifted.MinorAtlas.P59B003
public import Shifted.MinorAtlas.P59B004
public import Shifted.MinorAtlas.P59B005
@[expose] public section
namespace Shifted.PrimeAtlas.P59
set_option maxRecDepth 8000
set_option maxHeartbeats 0
def blocks : List (AtlasIndex.Block 59) := [
  AtlasIndex.of_full NativeAtlas.P59B000.codes (fun _ h => NativeAtlas.P59B000.grid h),
  AtlasIndex.of_full NativeAtlas.P59B001.codes (fun _ h => NativeAtlas.P59B001.grid h),
  AtlasIndex.of_full NativeAtlas.P59B002.codes (fun _ h => NativeAtlas.P59B002.grid h),
  AtlasIndex.of_full NativeAtlas.P59B003.codes (fun _ h => NativeAtlas.P59B003.grid h),
  AtlasIndex.of_full NativeAtlas.P59B004.codes (fun _ h => NativeAtlas.P59B004.grid h),
  AtlasIndex.of_full NativeAtlas.P59B005.codes (fun _ h => NativeAtlas.P59B005.grid h),
  AtlasIndex.of_full NativeAtlas.P59B006.codes (fun _ h => NativeAtlas.P59B006.grid h),
  AtlasIndex.of_full NativeAtlas.P59B007.codes (fun _ h => NativeAtlas.P59B007.grid h),
  AtlasIndex.of_full NativeAtlas.P59B008.codes (fun _ h => NativeAtlas.P59B008.grid h),
  AtlasIndex.of_full NativeAtlas.P59B009.codes (fun _ h => NativeAtlas.P59B009.grid h),
  AtlasIndex.of_full NativeAtlas.P59B010.codes (fun _ h => NativeAtlas.P59B010.grid h),
  AtlasIndex.of_full NativeAtlas.P59B011.codes (fun _ h => NativeAtlas.P59B011.grid h),
  AtlasIndex.of_full NativeAtlas.P59B012.codes (fun _ h => NativeAtlas.P59B012.grid h),
  AtlasIndex.of_full NativeAtlas.P59B013.codes (fun _ h => NativeAtlas.P59B013.grid h),
  AtlasIndex.of_full NativeAtlas.P59B014.codes (fun _ h => NativeAtlas.P59B014.grid h),
  AtlasIndex.of_full NativeAtlas.P59B015.codes (fun _ h => NativeAtlas.P59B015.grid h),
  AtlasIndex.of_full NativeAtlas.P59B016.codes (fun _ h => NativeAtlas.P59B016.grid h),
  AtlasIndex.of_full NativeAtlas.P59B017.codes (fun _ h => NativeAtlas.P59B017.grid h),
  AtlasIndex.of_full NativeAtlas.P59B018.codes (fun _ h => NativeAtlas.P59B018.grid h),
  AtlasIndex.of_full NativeAtlas.P59B019.codes (fun _ h => NativeAtlas.P59B019.grid h),
  AtlasIndex.of_full NativeAtlas.P59B020.codes (fun _ h => NativeAtlas.P59B020.grid h),
  AtlasIndex.of_full NativeAtlas.P59B021.codes (fun _ h => NativeAtlas.P59B021.grid h),
  AtlasIndex.of_full NativeAtlas.P59B022.codes (fun _ h => NativeAtlas.P59B022.grid h),
  AtlasIndex.of_full NativeAtlas.P59B023.codes (fun _ h => NativeAtlas.P59B023.grid h),
  AtlasIndex.of_full NativeAtlas.P59B024.codes (fun _ h => NativeAtlas.P59B024.grid h),
  AtlasIndex.of_full NativeAtlas.P59B025.codes (fun _ h => NativeAtlas.P59B025.grid h),
  AtlasIndex.of_full NativeAtlas.P59B026.codes (fun _ h => NativeAtlas.P59B026.grid h),
  AtlasIndex.of_full NativeAtlas.P59B027.codes (fun _ h => NativeAtlas.P59B027.grid h),
  AtlasIndex.of_full NativeAtlas.P59B028.codes (fun _ h => NativeAtlas.P59B028.grid h),
  AtlasIndex.of_full NativeAtlas.P59B029.codes (fun _ h => NativeAtlas.P59B029.grid h),
  AtlasIndex.of_full NativeAtlas.P59B030.codes (fun _ h => NativeAtlas.P59B030.grid h),
  AtlasIndex.of_full NativeAtlas.P59B031.codes (fun _ h => NativeAtlas.P59B031.grid h),
  AtlasIndex.of_full NativeAtlas.P59B032.codes (fun _ h => NativeAtlas.P59B032.grid h),
  AtlasIndex.of_full NativeAtlas.P59B033.codes (fun _ h => NativeAtlas.P59B033.grid h),
  AtlasIndex.of_full NativeAtlas.P59B034.codes (fun _ h => NativeAtlas.P59B034.grid h),
  AtlasIndex.of_full NativeAtlas.P59B035.codes (fun _ h => NativeAtlas.P59B035.grid h),
  AtlasIndex.of_full NativeAtlas.P59B036.codes (fun _ h => NativeAtlas.P59B036.grid h),
  AtlasIndex.of_full NativeAtlas.P59B037.codes (fun _ h => NativeAtlas.P59B037.grid h),
  AtlasIndex.of_full NativeAtlas.P59B038.codes (fun _ h => NativeAtlas.P59B038.grid h),
  AtlasIndex.of_full NativeAtlas.P59B039.codes (fun _ h => NativeAtlas.P59B039.grid h),
  AtlasIndex.of_full NativeAtlas.P59B040.codes (fun _ h => NativeAtlas.P59B040.grid h),
  AtlasIndex.of_full NativeAtlas.P59B041.codes (fun _ h => NativeAtlas.P59B041.grid h),
  AtlasIndex.of_full NativeAtlas.P59B042.codes (fun _ h => NativeAtlas.P59B042.grid h),
  AtlasIndex.of_full NativeAtlas.P59B043.codes (fun _ h => NativeAtlas.P59B043.grid h),
  AtlasIndex.of_full NativeAtlas.P59B044.codes (fun _ h => NativeAtlas.P59B044.grid h),
  AtlasIndex.of_full NativeAtlas.P59B045.codes (fun _ h => NativeAtlas.P59B045.grid h),
  AtlasIndex.of_full NativeAtlas.P59B046.codes (fun _ h => NativeAtlas.P59B046.grid h),
  AtlasIndex.of_full NativeAtlas.P59B047.codes (fun _ h => NativeAtlas.P59B047.grid h),
  ⟨MinorAtlas.P59B000.codes,fun _ h => MinorAtlas.P59B000.grid h⟩,
  ⟨MinorAtlas.P59B001.codes,fun _ h => MinorAtlas.P59B001.grid h⟩,
  ⟨MinorAtlas.P59B002.codes,fun _ h => MinorAtlas.P59B002.grid h⟩,
  ⟨MinorAtlas.P59B003.codes,fun _ h => MinorAtlas.P59B003.grid h⟩,
  ⟨MinorAtlas.P59B004.codes,fun _ h => MinorAtlas.P59B004.grid h⟩,
  ⟨MinorAtlas.P59B005.codes,fun _ h => MinorAtlas.P59B005.grid h⟩]
end Shifted.PrimeAtlas.P59
