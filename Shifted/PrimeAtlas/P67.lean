module
public import Shifted.AtlasIndex
public import Shifted.NativeAtlas.P67B000
public import Shifted.NativeAtlas.P67B001
public import Shifted.NativeAtlas.P67B002
public import Shifted.NativeAtlas.P67B003
public import Shifted.NativeAtlas.P67B004
public import Shifted.NativeAtlas.P67B005
public import Shifted.NativeAtlas.P67B006
public import Shifted.NativeAtlas.P67B007
public import Shifted.NativeAtlas.P67B008
public import Shifted.NativeAtlas.P67B009
public import Shifted.NativeAtlas.P67B010
public import Shifted.NativeAtlas.P67B011
public import Shifted.NativeAtlas.P67B012
public import Shifted.NativeAtlas.P67B013
public import Shifted.NativeAtlas.P67B014
public import Shifted.NativeAtlas.P67B015
public import Shifted.NativeAtlas.P67B016
public import Shifted.NativeAtlas.P67B017
public import Shifted.NativeAtlas.P67B018
public import Shifted.NativeAtlas.P67B019
public import Shifted.NativeAtlas.P67B020
public import Shifted.NativeAtlas.P67B021
public import Shifted.NativeAtlas.P67B022
public import Shifted.NativeAtlas.P67B023
public import Shifted.NativeAtlas.P67B024
public import Shifted.NativeAtlas.P67B025
public import Shifted.NativeAtlas.P67B026
public import Shifted.NativeAtlas.P67B027
public import Shifted.NativeAtlas.P67B028
public import Shifted.NativeAtlas.P67B029
public import Shifted.NativeAtlas.P67B030
public import Shifted.NativeAtlas.P67B031
public import Shifted.NativeAtlas.P67B032
public import Shifted.NativeAtlas.P67B033
public import Shifted.NativeAtlas.P67B034
public import Shifted.NativeAtlas.P67B035
public import Shifted.NativeAtlas.P67B036
public import Shifted.NativeAtlas.P67B037
public import Shifted.NativeAtlas.P67B038
public import Shifted.NativeAtlas.P67B039
public import Shifted.NativeAtlas.P67B040
public import Shifted.NativeAtlas.P67B041
public import Shifted.NativeAtlas.P67B042
public import Shifted.NativeAtlas.P67B043
public import Shifted.NativeAtlas.P67B044
public import Shifted.NativeAtlas.P67B045
public import Shifted.NativeAtlas.P67B046
public import Shifted.NativeAtlas.P67B047
public import Shifted.NativeAtlas.P67B048
public import Shifted.NativeAtlas.P67B049
public import Shifted.NativeAtlas.P67B050
public import Shifted.NativeAtlas.P67B051
public import Shifted.NativeAtlas.P67B052
public import Shifted.NativeAtlas.P67B053
public import Shifted.NativeAtlas.P67B054
public import Shifted.NativeAtlas.P67B055
public import Shifted.NativeAtlas.P67B056
public import Shifted.NativeAtlas.P67B057
public import Shifted.NativeAtlas.P67B058
public import Shifted.NativeAtlas.P67B059
public import Shifted.NativeAtlas.P67B060
public import Shifted.NativeAtlas.P67B061
public import Shifted.NativeAtlas.P67B062
public import Shifted.NativeAtlas.P67B063
public import Shifted.NativeAtlas.P67B064
public import Shifted.NativeAtlas.P67B065
public import Shifted.NativeAtlas.P67B066
public import Shifted.NativeAtlas.P67B067
public import Shifted.NativeAtlas.P67B068
public import Shifted.NativeAtlas.P67B069
public import Shifted.NativeAtlas.P67B070
public import Shifted.NativeAtlas.P67B071
public import Shifted.NativeAtlas.P67B072
public import Shifted.NativeAtlas.P67B073
public import Shifted.NativeAtlas.P67B074
public import Shifted.NativeAtlas.P67B075
public import Shifted.NativeAtlas.P67B076
public import Shifted.NativeAtlas.P67B077
public import Shifted.NativeAtlas.P67B078
public import Shifted.NativeAtlas.P67B079
public import Shifted.NativeAtlas.P67B080
public import Shifted.NativeAtlas.P67B081
public import Shifted.NativeAtlas.P67B082
public import Shifted.NativeAtlas.P67B083
public import Shifted.MinorAtlas.P67B000
public import Shifted.MinorAtlas.P67B001
public import Shifted.MinorAtlas.P67B002
public import Shifted.MinorAtlas.P67B003
public import Shifted.MinorAtlas.P67B004
public import Shifted.MinorAtlas.P67B005
public import Shifted.MinorAtlas.P67B006
public import Shifted.MinorAtlas.P67B007
@[expose] public section
namespace Shifted.PrimeAtlas.P67
set_option maxRecDepth 8000
set_option maxHeartbeats 0
def blocks : List (AtlasIndex.Block 67) := [
  AtlasIndex.of_full NativeAtlas.P67B000.codes (fun _ h => NativeAtlas.P67B000.grid h),
  AtlasIndex.of_full NativeAtlas.P67B001.codes (fun _ h => NativeAtlas.P67B001.grid h),
  AtlasIndex.of_full NativeAtlas.P67B002.codes (fun _ h => NativeAtlas.P67B002.grid h),
  AtlasIndex.of_full NativeAtlas.P67B003.codes (fun _ h => NativeAtlas.P67B003.grid h),
  AtlasIndex.of_full NativeAtlas.P67B004.codes (fun _ h => NativeAtlas.P67B004.grid h),
  AtlasIndex.of_full NativeAtlas.P67B005.codes (fun _ h => NativeAtlas.P67B005.grid h),
  AtlasIndex.of_full NativeAtlas.P67B006.codes (fun _ h => NativeAtlas.P67B006.grid h),
  AtlasIndex.of_full NativeAtlas.P67B007.codes (fun _ h => NativeAtlas.P67B007.grid h),
  AtlasIndex.of_full NativeAtlas.P67B008.codes (fun _ h => NativeAtlas.P67B008.grid h),
  AtlasIndex.of_full NativeAtlas.P67B009.codes (fun _ h => NativeAtlas.P67B009.grid h),
  AtlasIndex.of_full NativeAtlas.P67B010.codes (fun _ h => NativeAtlas.P67B010.grid h),
  AtlasIndex.of_full NativeAtlas.P67B011.codes (fun _ h => NativeAtlas.P67B011.grid h),
  AtlasIndex.of_full NativeAtlas.P67B012.codes (fun _ h => NativeAtlas.P67B012.grid h),
  AtlasIndex.of_full NativeAtlas.P67B013.codes (fun _ h => NativeAtlas.P67B013.grid h),
  AtlasIndex.of_full NativeAtlas.P67B014.codes (fun _ h => NativeAtlas.P67B014.grid h),
  AtlasIndex.of_full NativeAtlas.P67B015.codes (fun _ h => NativeAtlas.P67B015.grid h),
  AtlasIndex.of_full NativeAtlas.P67B016.codes (fun _ h => NativeAtlas.P67B016.grid h),
  AtlasIndex.of_full NativeAtlas.P67B017.codes (fun _ h => NativeAtlas.P67B017.grid h),
  AtlasIndex.of_full NativeAtlas.P67B018.codes (fun _ h => NativeAtlas.P67B018.grid h),
  AtlasIndex.of_full NativeAtlas.P67B019.codes (fun _ h => NativeAtlas.P67B019.grid h),
  AtlasIndex.of_full NativeAtlas.P67B020.codes (fun _ h => NativeAtlas.P67B020.grid h),
  AtlasIndex.of_full NativeAtlas.P67B021.codes (fun _ h => NativeAtlas.P67B021.grid h),
  AtlasIndex.of_full NativeAtlas.P67B022.codes (fun _ h => NativeAtlas.P67B022.grid h),
  AtlasIndex.of_full NativeAtlas.P67B023.codes (fun _ h => NativeAtlas.P67B023.grid h),
  AtlasIndex.of_full NativeAtlas.P67B024.codes (fun _ h => NativeAtlas.P67B024.grid h),
  AtlasIndex.of_full NativeAtlas.P67B025.codes (fun _ h => NativeAtlas.P67B025.grid h),
  AtlasIndex.of_full NativeAtlas.P67B026.codes (fun _ h => NativeAtlas.P67B026.grid h),
  AtlasIndex.of_full NativeAtlas.P67B027.codes (fun _ h => NativeAtlas.P67B027.grid h),
  AtlasIndex.of_full NativeAtlas.P67B028.codes (fun _ h => NativeAtlas.P67B028.grid h),
  AtlasIndex.of_full NativeAtlas.P67B029.codes (fun _ h => NativeAtlas.P67B029.grid h),
  AtlasIndex.of_full NativeAtlas.P67B030.codes (fun _ h => NativeAtlas.P67B030.grid h),
  AtlasIndex.of_full NativeAtlas.P67B031.codes (fun _ h => NativeAtlas.P67B031.grid h),
  AtlasIndex.of_full NativeAtlas.P67B032.codes (fun _ h => NativeAtlas.P67B032.grid h),
  AtlasIndex.of_full NativeAtlas.P67B033.codes (fun _ h => NativeAtlas.P67B033.grid h),
  AtlasIndex.of_full NativeAtlas.P67B034.codes (fun _ h => NativeAtlas.P67B034.grid h),
  AtlasIndex.of_full NativeAtlas.P67B035.codes (fun _ h => NativeAtlas.P67B035.grid h),
  AtlasIndex.of_full NativeAtlas.P67B036.codes (fun _ h => NativeAtlas.P67B036.grid h),
  AtlasIndex.of_full NativeAtlas.P67B037.codes (fun _ h => NativeAtlas.P67B037.grid h),
  AtlasIndex.of_full NativeAtlas.P67B038.codes (fun _ h => NativeAtlas.P67B038.grid h),
  AtlasIndex.of_full NativeAtlas.P67B039.codes (fun _ h => NativeAtlas.P67B039.grid h),
  AtlasIndex.of_full NativeAtlas.P67B040.codes (fun _ h => NativeAtlas.P67B040.grid h),
  AtlasIndex.of_full NativeAtlas.P67B041.codes (fun _ h => NativeAtlas.P67B041.grid h),
  AtlasIndex.of_full NativeAtlas.P67B042.codes (fun _ h => NativeAtlas.P67B042.grid h),
  AtlasIndex.of_full NativeAtlas.P67B043.codes (fun _ h => NativeAtlas.P67B043.grid h),
  AtlasIndex.of_full NativeAtlas.P67B044.codes (fun _ h => NativeAtlas.P67B044.grid h),
  AtlasIndex.of_full NativeAtlas.P67B045.codes (fun _ h => NativeAtlas.P67B045.grid h),
  AtlasIndex.of_full NativeAtlas.P67B046.codes (fun _ h => NativeAtlas.P67B046.grid h),
  AtlasIndex.of_full NativeAtlas.P67B047.codes (fun _ h => NativeAtlas.P67B047.grid h),
  AtlasIndex.of_full NativeAtlas.P67B048.codes (fun _ h => NativeAtlas.P67B048.grid h),
  AtlasIndex.of_full NativeAtlas.P67B049.codes (fun _ h => NativeAtlas.P67B049.grid h),
  AtlasIndex.of_full NativeAtlas.P67B050.codes (fun _ h => NativeAtlas.P67B050.grid h),
  AtlasIndex.of_full NativeAtlas.P67B051.codes (fun _ h => NativeAtlas.P67B051.grid h),
  AtlasIndex.of_full NativeAtlas.P67B052.codes (fun _ h => NativeAtlas.P67B052.grid h),
  AtlasIndex.of_full NativeAtlas.P67B053.codes (fun _ h => NativeAtlas.P67B053.grid h),
  AtlasIndex.of_full NativeAtlas.P67B054.codes (fun _ h => NativeAtlas.P67B054.grid h),
  AtlasIndex.of_full NativeAtlas.P67B055.codes (fun _ h => NativeAtlas.P67B055.grid h),
  AtlasIndex.of_full NativeAtlas.P67B056.codes (fun _ h => NativeAtlas.P67B056.grid h),
  AtlasIndex.of_full NativeAtlas.P67B057.codes (fun _ h => NativeAtlas.P67B057.grid h),
  AtlasIndex.of_full NativeAtlas.P67B058.codes (fun _ h => NativeAtlas.P67B058.grid h),
  AtlasIndex.of_full NativeAtlas.P67B059.codes (fun _ h => NativeAtlas.P67B059.grid h),
  AtlasIndex.of_full NativeAtlas.P67B060.codes (fun _ h => NativeAtlas.P67B060.grid h),
  AtlasIndex.of_full NativeAtlas.P67B061.codes (fun _ h => NativeAtlas.P67B061.grid h),
  AtlasIndex.of_full NativeAtlas.P67B062.codes (fun _ h => NativeAtlas.P67B062.grid h),
  AtlasIndex.of_full NativeAtlas.P67B063.codes (fun _ h => NativeAtlas.P67B063.grid h),
  AtlasIndex.of_full NativeAtlas.P67B064.codes (fun _ h => NativeAtlas.P67B064.grid h),
  AtlasIndex.of_full NativeAtlas.P67B065.codes (fun _ h => NativeAtlas.P67B065.grid h),
  AtlasIndex.of_full NativeAtlas.P67B066.codes (fun _ h => NativeAtlas.P67B066.grid h),
  AtlasIndex.of_full NativeAtlas.P67B067.codes (fun _ h => NativeAtlas.P67B067.grid h),
  AtlasIndex.of_full NativeAtlas.P67B068.codes (fun _ h => NativeAtlas.P67B068.grid h),
  AtlasIndex.of_full NativeAtlas.P67B069.codes (fun _ h => NativeAtlas.P67B069.grid h),
  AtlasIndex.of_full NativeAtlas.P67B070.codes (fun _ h => NativeAtlas.P67B070.grid h),
  AtlasIndex.of_full NativeAtlas.P67B071.codes (fun _ h => NativeAtlas.P67B071.grid h),
  AtlasIndex.of_full NativeAtlas.P67B072.codes (fun _ h => NativeAtlas.P67B072.grid h),
  AtlasIndex.of_full NativeAtlas.P67B073.codes (fun _ h => NativeAtlas.P67B073.grid h),
  AtlasIndex.of_full NativeAtlas.P67B074.codes (fun _ h => NativeAtlas.P67B074.grid h),
  AtlasIndex.of_full NativeAtlas.P67B075.codes (fun _ h => NativeAtlas.P67B075.grid h),
  AtlasIndex.of_full NativeAtlas.P67B076.codes (fun _ h => NativeAtlas.P67B076.grid h),
  AtlasIndex.of_full NativeAtlas.P67B077.codes (fun _ h => NativeAtlas.P67B077.grid h),
  AtlasIndex.of_full NativeAtlas.P67B078.codes (fun _ h => NativeAtlas.P67B078.grid h),
  AtlasIndex.of_full NativeAtlas.P67B079.codes (fun _ h => NativeAtlas.P67B079.grid h),
  AtlasIndex.of_full NativeAtlas.P67B080.codes (fun _ h => NativeAtlas.P67B080.grid h),
  AtlasIndex.of_full NativeAtlas.P67B081.codes (fun _ h => NativeAtlas.P67B081.grid h),
  AtlasIndex.of_full NativeAtlas.P67B082.codes (fun _ h => NativeAtlas.P67B082.grid h),
  AtlasIndex.of_full NativeAtlas.P67B083.codes (fun _ h => NativeAtlas.P67B083.grid h),
  ⟨MinorAtlas.P67B000.codes,fun _ h => MinorAtlas.P67B000.grid h⟩,
  ⟨MinorAtlas.P67B001.codes,fun _ h => MinorAtlas.P67B001.grid h⟩,
  ⟨MinorAtlas.P67B002.codes,fun _ h => MinorAtlas.P67B002.grid h⟩,
  ⟨MinorAtlas.P67B003.codes,fun _ h => MinorAtlas.P67B003.grid h⟩,
  ⟨MinorAtlas.P67B004.codes,fun _ h => MinorAtlas.P67B004.grid h⟩,
  ⟨MinorAtlas.P67B005.codes,fun _ h => MinorAtlas.P67B005.grid h⟩,
  ⟨MinorAtlas.P67B006.codes,fun _ h => MinorAtlas.P67B006.grid h⟩,
  ⟨MinorAtlas.P67B007.codes,fun _ h => MinorAtlas.P67B007.grid h⟩]
end Shifted.PrimeAtlas.P67
