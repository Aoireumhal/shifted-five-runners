module
public import Shifted.AtlasIndex
public import Shifted.NativeAtlas.P71B000
public import Shifted.NativeAtlas.P71B001
public import Shifted.NativeAtlas.P71B002
public import Shifted.NativeAtlas.P71B003
public import Shifted.NativeAtlas.P71B004
public import Shifted.NativeAtlas.P71B005
public import Shifted.NativeAtlas.P71B006
public import Shifted.NativeAtlas.P71B007
public import Shifted.NativeAtlas.P71B008
public import Shifted.NativeAtlas.P71B009
public import Shifted.NativeAtlas.P71B010
public import Shifted.NativeAtlas.P71B011
public import Shifted.NativeAtlas.P71B012
public import Shifted.NativeAtlas.P71B013
public import Shifted.NativeAtlas.P71B014
public import Shifted.NativeAtlas.P71B015
public import Shifted.NativeAtlas.P71B016
public import Shifted.NativeAtlas.P71B017
public import Shifted.NativeAtlas.P71B018
public import Shifted.NativeAtlas.P71B019
public import Shifted.NativeAtlas.P71B020
public import Shifted.NativeAtlas.P71B021
public import Shifted.NativeAtlas.P71B022
public import Shifted.NativeAtlas.P71B023
public import Shifted.NativeAtlas.P71B024
public import Shifted.NativeAtlas.P71B025
public import Shifted.NativeAtlas.P71B026
public import Shifted.NativeAtlas.P71B027
public import Shifted.NativeAtlas.P71B028
public import Shifted.NativeAtlas.P71B029
public import Shifted.NativeAtlas.P71B030
public import Shifted.NativeAtlas.P71B031
public import Shifted.NativeAtlas.P71B032
public import Shifted.NativeAtlas.P71B033
public import Shifted.NativeAtlas.P71B034
public import Shifted.NativeAtlas.P71B035
public import Shifted.NativeAtlas.P71B036
public import Shifted.NativeAtlas.P71B037
public import Shifted.NativeAtlas.P71B038
public import Shifted.NativeAtlas.P71B039
public import Shifted.NativeAtlas.P71B040
public import Shifted.NativeAtlas.P71B041
public import Shifted.NativeAtlas.P71B042
public import Shifted.NativeAtlas.P71B043
public import Shifted.NativeAtlas.P71B044
public import Shifted.NativeAtlas.P71B045
public import Shifted.NativeAtlas.P71B046
public import Shifted.NativeAtlas.P71B047
public import Shifted.NativeAtlas.P71B048
public import Shifted.NativeAtlas.P71B049
public import Shifted.NativeAtlas.P71B050
public import Shifted.NativeAtlas.P71B051
public import Shifted.NativeAtlas.P71B052
public import Shifted.NativeAtlas.P71B053
public import Shifted.NativeAtlas.P71B054
public import Shifted.NativeAtlas.P71B055
public import Shifted.NativeAtlas.P71B056
public import Shifted.NativeAtlas.P71B057
public import Shifted.NativeAtlas.P71B058
public import Shifted.NativeAtlas.P71B059
public import Shifted.NativeAtlas.P71B060
public import Shifted.NativeAtlas.P71B061
public import Shifted.NativeAtlas.P71B062
public import Shifted.NativeAtlas.P71B063
public import Shifted.NativeAtlas.P71B064
public import Shifted.NativeAtlas.P71B065
public import Shifted.NativeAtlas.P71B066
public import Shifted.NativeAtlas.P71B067
public import Shifted.NativeAtlas.P71B068
public import Shifted.NativeAtlas.P71B069
public import Shifted.NativeAtlas.P71B070
public import Shifted.NativeAtlas.P71B071
public import Shifted.NativeAtlas.P71B072
public import Shifted.NativeAtlas.P71B073
public import Shifted.NativeAtlas.P71B074
public import Shifted.NativeAtlas.P71B075
public import Shifted.NativeAtlas.P71B076
public import Shifted.NativeAtlas.P71B077
public import Shifted.NativeAtlas.P71B078
public import Shifted.NativeAtlas.P71B079
public import Shifted.NativeAtlas.P71B080
public import Shifted.NativeAtlas.P71B081
public import Shifted.NativeAtlas.P71B082
public import Shifted.NativeAtlas.P71B083
public import Shifted.NativeAtlas.P71B084
public import Shifted.NativeAtlas.P71B085
public import Shifted.NativeAtlas.P71B086
public import Shifted.NativeAtlas.P71B087
public import Shifted.NativeAtlas.P71B088
public import Shifted.NativeAtlas.P71B089
public import Shifted.NativeAtlas.P71B090
public import Shifted.NativeAtlas.P71B091
public import Shifted.NativeAtlas.P71B092
public import Shifted.NativeAtlas.P71B093
public import Shifted.NativeAtlas.P71B094
public import Shifted.NativeAtlas.P71B095
public import Shifted.NativeAtlas.P71B096
public import Shifted.NativeAtlas.P71B097
public import Shifted.NativeAtlas.P71B098
public import Shifted.NativeAtlas.P71B099
public import Shifted.NativeAtlas.P71B100
public import Shifted.NativeAtlas.P71B101
public import Shifted.NativeAtlas.P71B102
public import Shifted.NativeAtlas.P71B103
public import Shifted.NativeAtlas.P71B104
public import Shifted.NativeAtlas.P71B105
public import Shifted.NativeAtlas.P71B106
public import Shifted.NativeAtlas.P71B107
public import Shifted.NativeAtlas.P71B108
public import Shifted.NativeAtlas.P71B109
public import Shifted.NativeAtlas.P71B110
public import Shifted.NativeAtlas.P71B111
public import Shifted.MinorAtlas.P71B000
public import Shifted.MinorAtlas.P71B001
public import Shifted.MinorAtlas.P71B002
public import Shifted.MinorAtlas.P71B003
public import Shifted.MinorAtlas.P71B004
public import Shifted.MinorAtlas.P71B005
public import Shifted.MinorAtlas.P71B006
public import Shifted.MinorAtlas.P71B007
public import Shifted.MinorAtlas.P71B008
@[expose] public section
namespace Shifted.PrimeAtlas.P71
set_option maxRecDepth 8000
set_option maxHeartbeats 0
def blocks : List (AtlasIndex.Block 71) := [
  AtlasIndex.of_full NativeAtlas.P71B000.codes (fun _ h => NativeAtlas.P71B000.grid h),
  AtlasIndex.of_full NativeAtlas.P71B001.codes (fun _ h => NativeAtlas.P71B001.grid h),
  AtlasIndex.of_full NativeAtlas.P71B002.codes (fun _ h => NativeAtlas.P71B002.grid h),
  AtlasIndex.of_full NativeAtlas.P71B003.codes (fun _ h => NativeAtlas.P71B003.grid h),
  AtlasIndex.of_full NativeAtlas.P71B004.codes (fun _ h => NativeAtlas.P71B004.grid h),
  AtlasIndex.of_full NativeAtlas.P71B005.codes (fun _ h => NativeAtlas.P71B005.grid h),
  AtlasIndex.of_full NativeAtlas.P71B006.codes (fun _ h => NativeAtlas.P71B006.grid h),
  AtlasIndex.of_full NativeAtlas.P71B007.codes (fun _ h => NativeAtlas.P71B007.grid h),
  AtlasIndex.of_full NativeAtlas.P71B008.codes (fun _ h => NativeAtlas.P71B008.grid h),
  AtlasIndex.of_full NativeAtlas.P71B009.codes (fun _ h => NativeAtlas.P71B009.grid h),
  AtlasIndex.of_full NativeAtlas.P71B010.codes (fun _ h => NativeAtlas.P71B010.grid h),
  AtlasIndex.of_full NativeAtlas.P71B011.codes (fun _ h => NativeAtlas.P71B011.grid h),
  AtlasIndex.of_full NativeAtlas.P71B012.codes (fun _ h => NativeAtlas.P71B012.grid h),
  AtlasIndex.of_full NativeAtlas.P71B013.codes (fun _ h => NativeAtlas.P71B013.grid h),
  AtlasIndex.of_full NativeAtlas.P71B014.codes (fun _ h => NativeAtlas.P71B014.grid h),
  AtlasIndex.of_full NativeAtlas.P71B015.codes (fun _ h => NativeAtlas.P71B015.grid h),
  AtlasIndex.of_full NativeAtlas.P71B016.codes (fun _ h => NativeAtlas.P71B016.grid h),
  AtlasIndex.of_full NativeAtlas.P71B017.codes (fun _ h => NativeAtlas.P71B017.grid h),
  AtlasIndex.of_full NativeAtlas.P71B018.codes (fun _ h => NativeAtlas.P71B018.grid h),
  AtlasIndex.of_full NativeAtlas.P71B019.codes (fun _ h => NativeAtlas.P71B019.grid h),
  AtlasIndex.of_full NativeAtlas.P71B020.codes (fun _ h => NativeAtlas.P71B020.grid h),
  AtlasIndex.of_full NativeAtlas.P71B021.codes (fun _ h => NativeAtlas.P71B021.grid h),
  AtlasIndex.of_full NativeAtlas.P71B022.codes (fun _ h => NativeAtlas.P71B022.grid h),
  AtlasIndex.of_full NativeAtlas.P71B023.codes (fun _ h => NativeAtlas.P71B023.grid h),
  AtlasIndex.of_full NativeAtlas.P71B024.codes (fun _ h => NativeAtlas.P71B024.grid h),
  AtlasIndex.of_full NativeAtlas.P71B025.codes (fun _ h => NativeAtlas.P71B025.grid h),
  AtlasIndex.of_full NativeAtlas.P71B026.codes (fun _ h => NativeAtlas.P71B026.grid h),
  AtlasIndex.of_full NativeAtlas.P71B027.codes (fun _ h => NativeAtlas.P71B027.grid h),
  AtlasIndex.of_full NativeAtlas.P71B028.codes (fun _ h => NativeAtlas.P71B028.grid h),
  AtlasIndex.of_full NativeAtlas.P71B029.codes (fun _ h => NativeAtlas.P71B029.grid h),
  AtlasIndex.of_full NativeAtlas.P71B030.codes (fun _ h => NativeAtlas.P71B030.grid h),
  AtlasIndex.of_full NativeAtlas.P71B031.codes (fun _ h => NativeAtlas.P71B031.grid h),
  AtlasIndex.of_full NativeAtlas.P71B032.codes (fun _ h => NativeAtlas.P71B032.grid h),
  AtlasIndex.of_full NativeAtlas.P71B033.codes (fun _ h => NativeAtlas.P71B033.grid h),
  AtlasIndex.of_full NativeAtlas.P71B034.codes (fun _ h => NativeAtlas.P71B034.grid h),
  AtlasIndex.of_full NativeAtlas.P71B035.codes (fun _ h => NativeAtlas.P71B035.grid h),
  AtlasIndex.of_full NativeAtlas.P71B036.codes (fun _ h => NativeAtlas.P71B036.grid h),
  AtlasIndex.of_full NativeAtlas.P71B037.codes (fun _ h => NativeAtlas.P71B037.grid h),
  AtlasIndex.of_full NativeAtlas.P71B038.codes (fun _ h => NativeAtlas.P71B038.grid h),
  AtlasIndex.of_full NativeAtlas.P71B039.codes (fun _ h => NativeAtlas.P71B039.grid h),
  AtlasIndex.of_full NativeAtlas.P71B040.codes (fun _ h => NativeAtlas.P71B040.grid h),
  AtlasIndex.of_full NativeAtlas.P71B041.codes (fun _ h => NativeAtlas.P71B041.grid h),
  AtlasIndex.of_full NativeAtlas.P71B042.codes (fun _ h => NativeAtlas.P71B042.grid h),
  AtlasIndex.of_full NativeAtlas.P71B043.codes (fun _ h => NativeAtlas.P71B043.grid h),
  AtlasIndex.of_full NativeAtlas.P71B044.codes (fun _ h => NativeAtlas.P71B044.grid h),
  AtlasIndex.of_full NativeAtlas.P71B045.codes (fun _ h => NativeAtlas.P71B045.grid h),
  AtlasIndex.of_full NativeAtlas.P71B046.codes (fun _ h => NativeAtlas.P71B046.grid h),
  AtlasIndex.of_full NativeAtlas.P71B047.codes (fun _ h => NativeAtlas.P71B047.grid h),
  AtlasIndex.of_full NativeAtlas.P71B048.codes (fun _ h => NativeAtlas.P71B048.grid h),
  AtlasIndex.of_full NativeAtlas.P71B049.codes (fun _ h => NativeAtlas.P71B049.grid h),
  AtlasIndex.of_full NativeAtlas.P71B050.codes (fun _ h => NativeAtlas.P71B050.grid h),
  AtlasIndex.of_full NativeAtlas.P71B051.codes (fun _ h => NativeAtlas.P71B051.grid h),
  AtlasIndex.of_full NativeAtlas.P71B052.codes (fun _ h => NativeAtlas.P71B052.grid h),
  AtlasIndex.of_full NativeAtlas.P71B053.codes (fun _ h => NativeAtlas.P71B053.grid h),
  AtlasIndex.of_full NativeAtlas.P71B054.codes (fun _ h => NativeAtlas.P71B054.grid h),
  AtlasIndex.of_full NativeAtlas.P71B055.codes (fun _ h => NativeAtlas.P71B055.grid h),
  AtlasIndex.of_full NativeAtlas.P71B056.codes (fun _ h => NativeAtlas.P71B056.grid h),
  AtlasIndex.of_full NativeAtlas.P71B057.codes (fun _ h => NativeAtlas.P71B057.grid h),
  AtlasIndex.of_full NativeAtlas.P71B058.codes (fun _ h => NativeAtlas.P71B058.grid h),
  AtlasIndex.of_full NativeAtlas.P71B059.codes (fun _ h => NativeAtlas.P71B059.grid h),
  AtlasIndex.of_full NativeAtlas.P71B060.codes (fun _ h => NativeAtlas.P71B060.grid h),
  AtlasIndex.of_full NativeAtlas.P71B061.codes (fun _ h => NativeAtlas.P71B061.grid h),
  AtlasIndex.of_full NativeAtlas.P71B062.codes (fun _ h => NativeAtlas.P71B062.grid h),
  AtlasIndex.of_full NativeAtlas.P71B063.codes (fun _ h => NativeAtlas.P71B063.grid h),
  AtlasIndex.of_full NativeAtlas.P71B064.codes (fun _ h => NativeAtlas.P71B064.grid h),
  AtlasIndex.of_full NativeAtlas.P71B065.codes (fun _ h => NativeAtlas.P71B065.grid h),
  AtlasIndex.of_full NativeAtlas.P71B066.codes (fun _ h => NativeAtlas.P71B066.grid h),
  AtlasIndex.of_full NativeAtlas.P71B067.codes (fun _ h => NativeAtlas.P71B067.grid h),
  AtlasIndex.of_full NativeAtlas.P71B068.codes (fun _ h => NativeAtlas.P71B068.grid h),
  AtlasIndex.of_full NativeAtlas.P71B069.codes (fun _ h => NativeAtlas.P71B069.grid h),
  AtlasIndex.of_full NativeAtlas.P71B070.codes (fun _ h => NativeAtlas.P71B070.grid h),
  AtlasIndex.of_full NativeAtlas.P71B071.codes (fun _ h => NativeAtlas.P71B071.grid h),
  AtlasIndex.of_full NativeAtlas.P71B072.codes (fun _ h => NativeAtlas.P71B072.grid h),
  AtlasIndex.of_full NativeAtlas.P71B073.codes (fun _ h => NativeAtlas.P71B073.grid h),
  AtlasIndex.of_full NativeAtlas.P71B074.codes (fun _ h => NativeAtlas.P71B074.grid h),
  AtlasIndex.of_full NativeAtlas.P71B075.codes (fun _ h => NativeAtlas.P71B075.grid h),
  AtlasIndex.of_full NativeAtlas.P71B076.codes (fun _ h => NativeAtlas.P71B076.grid h),
  AtlasIndex.of_full NativeAtlas.P71B077.codes (fun _ h => NativeAtlas.P71B077.grid h),
  AtlasIndex.of_full NativeAtlas.P71B078.codes (fun _ h => NativeAtlas.P71B078.grid h),
  AtlasIndex.of_full NativeAtlas.P71B079.codes (fun _ h => NativeAtlas.P71B079.grid h),
  AtlasIndex.of_full NativeAtlas.P71B080.codes (fun _ h => NativeAtlas.P71B080.grid h),
  AtlasIndex.of_full NativeAtlas.P71B081.codes (fun _ h => NativeAtlas.P71B081.grid h),
  AtlasIndex.of_full NativeAtlas.P71B082.codes (fun _ h => NativeAtlas.P71B082.grid h),
  AtlasIndex.of_full NativeAtlas.P71B083.codes (fun _ h => NativeAtlas.P71B083.grid h),
  AtlasIndex.of_full NativeAtlas.P71B084.codes (fun _ h => NativeAtlas.P71B084.grid h),
  AtlasIndex.of_full NativeAtlas.P71B085.codes (fun _ h => NativeAtlas.P71B085.grid h),
  AtlasIndex.of_full NativeAtlas.P71B086.codes (fun _ h => NativeAtlas.P71B086.grid h),
  AtlasIndex.of_full NativeAtlas.P71B087.codes (fun _ h => NativeAtlas.P71B087.grid h),
  AtlasIndex.of_full NativeAtlas.P71B088.codes (fun _ h => NativeAtlas.P71B088.grid h),
  AtlasIndex.of_full NativeAtlas.P71B089.codes (fun _ h => NativeAtlas.P71B089.grid h),
  AtlasIndex.of_full NativeAtlas.P71B090.codes (fun _ h => NativeAtlas.P71B090.grid h),
  AtlasIndex.of_full NativeAtlas.P71B091.codes (fun _ h => NativeAtlas.P71B091.grid h),
  AtlasIndex.of_full NativeAtlas.P71B092.codes (fun _ h => NativeAtlas.P71B092.grid h),
  AtlasIndex.of_full NativeAtlas.P71B093.codes (fun _ h => NativeAtlas.P71B093.grid h),
  AtlasIndex.of_full NativeAtlas.P71B094.codes (fun _ h => NativeAtlas.P71B094.grid h),
  AtlasIndex.of_full NativeAtlas.P71B095.codes (fun _ h => NativeAtlas.P71B095.grid h),
  AtlasIndex.of_full NativeAtlas.P71B096.codes (fun _ h => NativeAtlas.P71B096.grid h),
  AtlasIndex.of_full NativeAtlas.P71B097.codes (fun _ h => NativeAtlas.P71B097.grid h),
  AtlasIndex.of_full NativeAtlas.P71B098.codes (fun _ h => NativeAtlas.P71B098.grid h),
  AtlasIndex.of_full NativeAtlas.P71B099.codes (fun _ h => NativeAtlas.P71B099.grid h),
  AtlasIndex.of_full NativeAtlas.P71B100.codes (fun _ h => NativeAtlas.P71B100.grid h),
  AtlasIndex.of_full NativeAtlas.P71B101.codes (fun _ h => NativeAtlas.P71B101.grid h),
  AtlasIndex.of_full NativeAtlas.P71B102.codes (fun _ h => NativeAtlas.P71B102.grid h),
  AtlasIndex.of_full NativeAtlas.P71B103.codes (fun _ h => NativeAtlas.P71B103.grid h),
  AtlasIndex.of_full NativeAtlas.P71B104.codes (fun _ h => NativeAtlas.P71B104.grid h),
  AtlasIndex.of_full NativeAtlas.P71B105.codes (fun _ h => NativeAtlas.P71B105.grid h),
  AtlasIndex.of_full NativeAtlas.P71B106.codes (fun _ h => NativeAtlas.P71B106.grid h),
  AtlasIndex.of_full NativeAtlas.P71B107.codes (fun _ h => NativeAtlas.P71B107.grid h),
  AtlasIndex.of_full NativeAtlas.P71B108.codes (fun _ h => NativeAtlas.P71B108.grid h),
  AtlasIndex.of_full NativeAtlas.P71B109.codes (fun _ h => NativeAtlas.P71B109.grid h),
  AtlasIndex.of_full NativeAtlas.P71B110.codes (fun _ h => NativeAtlas.P71B110.grid h),
  AtlasIndex.of_full NativeAtlas.P71B111.codes (fun _ h => NativeAtlas.P71B111.grid h),
  ⟨MinorAtlas.P71B000.codes,fun _ h => MinorAtlas.P71B000.grid h⟩,
  ⟨MinorAtlas.P71B001.codes,fun _ h => MinorAtlas.P71B001.grid h⟩,
  ⟨MinorAtlas.P71B002.codes,fun _ h => MinorAtlas.P71B002.grid h⟩,
  ⟨MinorAtlas.P71B003.codes,fun _ h => MinorAtlas.P71B003.grid h⟩,
  ⟨MinorAtlas.P71B004.codes,fun _ h => MinorAtlas.P71B004.grid h⟩,
  ⟨MinorAtlas.P71B005.codes,fun _ h => MinorAtlas.P71B005.grid h⟩,
  ⟨MinorAtlas.P71B006.codes,fun _ h => MinorAtlas.P71B006.grid h⟩,
  ⟨MinorAtlas.P71B007.codes,fun _ h => MinorAtlas.P71B007.grid h⟩,
  ⟨MinorAtlas.P71B008.codes,fun _ h => MinorAtlas.P71B008.grid h⟩]
end Shifted.PrimeAtlas.P71
