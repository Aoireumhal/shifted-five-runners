module
public import Shifted.AtlasIndex
public import Shifted.NativeAtlas.P61B000
public import Shifted.NativeAtlas.P61B001
public import Shifted.NativeAtlas.P61B002
public import Shifted.NativeAtlas.P61B003
public import Shifted.NativeAtlas.P61B004
public import Shifted.NativeAtlas.P61B005
public import Shifted.NativeAtlas.P61B006
public import Shifted.NativeAtlas.P61B007
public import Shifted.NativeAtlas.P61B008
public import Shifted.NativeAtlas.P61B009
public import Shifted.NativeAtlas.P61B010
public import Shifted.NativeAtlas.P61B011
public import Shifted.NativeAtlas.P61B012
public import Shifted.NativeAtlas.P61B013
public import Shifted.NativeAtlas.P61B014
public import Shifted.NativeAtlas.P61B015
public import Shifted.NativeAtlas.P61B016
public import Shifted.NativeAtlas.P61B017
public import Shifted.NativeAtlas.P61B018
public import Shifted.NativeAtlas.P61B019
public import Shifted.NativeAtlas.P61B020
public import Shifted.NativeAtlas.P61B021
public import Shifted.NativeAtlas.P61B022
public import Shifted.NativeAtlas.P61B023
public import Shifted.NativeAtlas.P61B024
public import Shifted.NativeAtlas.P61B025
public import Shifted.NativeAtlas.P61B026
public import Shifted.NativeAtlas.P61B027
public import Shifted.NativeAtlas.P61B028
public import Shifted.NativeAtlas.P61B029
public import Shifted.NativeAtlas.P61B030
public import Shifted.NativeAtlas.P61B031
public import Shifted.NativeAtlas.P61B032
public import Shifted.NativeAtlas.P61B033
public import Shifted.NativeAtlas.P61B034
public import Shifted.NativeAtlas.P61B035
public import Shifted.NativeAtlas.P61B036
public import Shifted.NativeAtlas.P61B037
public import Shifted.NativeAtlas.P61B038
public import Shifted.NativeAtlas.P61B039
public import Shifted.NativeAtlas.P61B040
public import Shifted.NativeAtlas.P61B041
public import Shifted.NativeAtlas.P61B042
public import Shifted.NativeAtlas.P61B043
public import Shifted.NativeAtlas.P61B044
public import Shifted.NativeAtlas.P61B045
public import Shifted.NativeAtlas.P61B046
public import Shifted.NativeAtlas.P61B047
public import Shifted.NativeAtlas.P61B048
public import Shifted.NativeAtlas.P61B049
public import Shifted.NativeAtlas.P61B050
public import Shifted.NativeAtlas.P61B051
public import Shifted.NativeAtlas.P61B052
public import Shifted.NativeAtlas.P61B053
public import Shifted.MinorAtlas.P61B000
public import Shifted.MinorAtlas.P61B001
public import Shifted.MinorAtlas.P61B002
public import Shifted.MinorAtlas.P61B003
public import Shifted.MinorAtlas.P61B004
public import Shifted.MinorAtlas.P61B005
@[expose] public section
namespace Shifted.PrimeAtlas.P61
set_option maxRecDepth 8000
set_option maxHeartbeats 0
def blocks : List (AtlasIndex.Block 61) := [
  AtlasIndex.of_full NativeAtlas.P61B000.codes (fun _ h => NativeAtlas.P61B000.grid h),
  AtlasIndex.of_full NativeAtlas.P61B001.codes (fun _ h => NativeAtlas.P61B001.grid h),
  AtlasIndex.of_full NativeAtlas.P61B002.codes (fun _ h => NativeAtlas.P61B002.grid h),
  AtlasIndex.of_full NativeAtlas.P61B003.codes (fun _ h => NativeAtlas.P61B003.grid h),
  AtlasIndex.of_full NativeAtlas.P61B004.codes (fun _ h => NativeAtlas.P61B004.grid h),
  AtlasIndex.of_full NativeAtlas.P61B005.codes (fun _ h => NativeAtlas.P61B005.grid h),
  AtlasIndex.of_full NativeAtlas.P61B006.codes (fun _ h => NativeAtlas.P61B006.grid h),
  AtlasIndex.of_full NativeAtlas.P61B007.codes (fun _ h => NativeAtlas.P61B007.grid h),
  AtlasIndex.of_full NativeAtlas.P61B008.codes (fun _ h => NativeAtlas.P61B008.grid h),
  AtlasIndex.of_full NativeAtlas.P61B009.codes (fun _ h => NativeAtlas.P61B009.grid h),
  AtlasIndex.of_full NativeAtlas.P61B010.codes (fun _ h => NativeAtlas.P61B010.grid h),
  AtlasIndex.of_full NativeAtlas.P61B011.codes (fun _ h => NativeAtlas.P61B011.grid h),
  AtlasIndex.of_full NativeAtlas.P61B012.codes (fun _ h => NativeAtlas.P61B012.grid h),
  AtlasIndex.of_full NativeAtlas.P61B013.codes (fun _ h => NativeAtlas.P61B013.grid h),
  AtlasIndex.of_full NativeAtlas.P61B014.codes (fun _ h => NativeAtlas.P61B014.grid h),
  AtlasIndex.of_full NativeAtlas.P61B015.codes (fun _ h => NativeAtlas.P61B015.grid h),
  AtlasIndex.of_full NativeAtlas.P61B016.codes (fun _ h => NativeAtlas.P61B016.grid h),
  AtlasIndex.of_full NativeAtlas.P61B017.codes (fun _ h => NativeAtlas.P61B017.grid h),
  AtlasIndex.of_full NativeAtlas.P61B018.codes (fun _ h => NativeAtlas.P61B018.grid h),
  AtlasIndex.of_full NativeAtlas.P61B019.codes (fun _ h => NativeAtlas.P61B019.grid h),
  AtlasIndex.of_full NativeAtlas.P61B020.codes (fun _ h => NativeAtlas.P61B020.grid h),
  AtlasIndex.of_full NativeAtlas.P61B021.codes (fun _ h => NativeAtlas.P61B021.grid h),
  AtlasIndex.of_full NativeAtlas.P61B022.codes (fun _ h => NativeAtlas.P61B022.grid h),
  AtlasIndex.of_full NativeAtlas.P61B023.codes (fun _ h => NativeAtlas.P61B023.grid h),
  AtlasIndex.of_full NativeAtlas.P61B024.codes (fun _ h => NativeAtlas.P61B024.grid h),
  AtlasIndex.of_full NativeAtlas.P61B025.codes (fun _ h => NativeAtlas.P61B025.grid h),
  AtlasIndex.of_full NativeAtlas.P61B026.codes (fun _ h => NativeAtlas.P61B026.grid h),
  AtlasIndex.of_full NativeAtlas.P61B027.codes (fun _ h => NativeAtlas.P61B027.grid h),
  AtlasIndex.of_full NativeAtlas.P61B028.codes (fun _ h => NativeAtlas.P61B028.grid h),
  AtlasIndex.of_full NativeAtlas.P61B029.codes (fun _ h => NativeAtlas.P61B029.grid h),
  AtlasIndex.of_full NativeAtlas.P61B030.codes (fun _ h => NativeAtlas.P61B030.grid h),
  AtlasIndex.of_full NativeAtlas.P61B031.codes (fun _ h => NativeAtlas.P61B031.grid h),
  AtlasIndex.of_full NativeAtlas.P61B032.codes (fun _ h => NativeAtlas.P61B032.grid h),
  AtlasIndex.of_full NativeAtlas.P61B033.codes (fun _ h => NativeAtlas.P61B033.grid h),
  AtlasIndex.of_full NativeAtlas.P61B034.codes (fun _ h => NativeAtlas.P61B034.grid h),
  AtlasIndex.of_full NativeAtlas.P61B035.codes (fun _ h => NativeAtlas.P61B035.grid h),
  AtlasIndex.of_full NativeAtlas.P61B036.codes (fun _ h => NativeAtlas.P61B036.grid h),
  AtlasIndex.of_full NativeAtlas.P61B037.codes (fun _ h => NativeAtlas.P61B037.grid h),
  AtlasIndex.of_full NativeAtlas.P61B038.codes (fun _ h => NativeAtlas.P61B038.grid h),
  AtlasIndex.of_full NativeAtlas.P61B039.codes (fun _ h => NativeAtlas.P61B039.grid h),
  AtlasIndex.of_full NativeAtlas.P61B040.codes (fun _ h => NativeAtlas.P61B040.grid h),
  AtlasIndex.of_full NativeAtlas.P61B041.codes (fun _ h => NativeAtlas.P61B041.grid h),
  AtlasIndex.of_full NativeAtlas.P61B042.codes (fun _ h => NativeAtlas.P61B042.grid h),
  AtlasIndex.of_full NativeAtlas.P61B043.codes (fun _ h => NativeAtlas.P61B043.grid h),
  AtlasIndex.of_full NativeAtlas.P61B044.codes (fun _ h => NativeAtlas.P61B044.grid h),
  AtlasIndex.of_full NativeAtlas.P61B045.codes (fun _ h => NativeAtlas.P61B045.grid h),
  AtlasIndex.of_full NativeAtlas.P61B046.codes (fun _ h => NativeAtlas.P61B046.grid h),
  AtlasIndex.of_full NativeAtlas.P61B047.codes (fun _ h => NativeAtlas.P61B047.grid h),
  AtlasIndex.of_full NativeAtlas.P61B048.codes (fun _ h => NativeAtlas.P61B048.grid h),
  AtlasIndex.of_full NativeAtlas.P61B049.codes (fun _ h => NativeAtlas.P61B049.grid h),
  AtlasIndex.of_full NativeAtlas.P61B050.codes (fun _ h => NativeAtlas.P61B050.grid h),
  AtlasIndex.of_full NativeAtlas.P61B051.codes (fun _ h => NativeAtlas.P61B051.grid h),
  AtlasIndex.of_full NativeAtlas.P61B052.codes (fun _ h => NativeAtlas.P61B052.grid h),
  AtlasIndex.of_full NativeAtlas.P61B053.codes (fun _ h => NativeAtlas.P61B053.grid h),
  ⟨MinorAtlas.P61B000.codes,fun _ h => MinorAtlas.P61B000.grid h⟩,
  ⟨MinorAtlas.P61B001.codes,fun _ h => MinorAtlas.P61B001.grid h⟩,
  ⟨MinorAtlas.P61B002.codes,fun _ h => MinorAtlas.P61B002.grid h⟩,
  ⟨MinorAtlas.P61B003.codes,fun _ h => MinorAtlas.P61B003.grid h⟩,
  ⟨MinorAtlas.P61B004.codes,fun _ h => MinorAtlas.P61B004.grid h⟩,
  ⟨MinorAtlas.P61B005.codes,fun _ h => MinorAtlas.P61B005.grid h⟩]
end Shifted.PrimeAtlas.P61
