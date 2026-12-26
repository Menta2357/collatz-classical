import ShadowOrientedAtlas1024G
namespace ShadowOrientedAtlas128Suffix
open Phase85Unweighted ShadowOrientedChecker ShadowOrientedMinimum
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def chunk0 : List Cert := [
  ⟨⟨11,128⟩,false,⟨89,972⟩,
   [⟨.forward,⟨476,5184⟩⟩, ⟨.forward,⟨238,2592⟩⟩, ⟨.forward,⟨119,1296⟩⟩, ⟨.backward,⟨79,864⟩⟩, ⟨.backward,⟨158,1728⟩⟩, ⟨.lift ⟨52,576⟩,⟨1424,15552⟩⟩, ⟨.forward,⟨712,7776⟩⟩, ⟨.forward,⟨356,3888⟩⟩, ⟨.forward,⟨178,1944⟩⟩, ⟨.forward,⟨89,972⟩⟩],
   [⟨.forward,⟨53,576⟩⟩, ⟨.forward,⟨80,864⟩⟩, ⟨.forward,⟨40,432⟩⟩, ⟨.forward,⟨20,216⟩⟩, ⟨.backward,⟨13,144⟩⟩, ⟨.backward,⟨26,288⟩⟩, ⟨.lift ⟨8,96⟩,⟨236,2592⟩⟩, ⟨.forward,⟨118,1296⟩⟩, ⟨.forward,⟨59,648⟩⟩, ⟨.forward,⟨89,972⟩⟩]⟩,
  ⟨⟨12,128⟩,true,⟨8,81⟩,
   [⟨.forward,⟨19,192⟩⟩, ⟨.forward,⟨29,288⟩⟩, ⟨.forward,⟨44,432⟩⟩, ⟨.forward,⟨22,216⟩⟩, ⟨.forward,⟨11,108⟩⟩, ⟨.backward,⟨7,72⟩⟩, ⟨.backward,⟨14,144⟩⟩, ⟨.lift ⟨4,48⟩,⟨128,1296⟩⟩, ⟨.forward,⟨64,648⟩⟩, ⟨.forward,⟨32,324⟩⟩, ⟨.forward,⟨16,162⟩⟩, ⟨.forward,⟨8,81⟩⟩],
   [⟨.forward,⟨172,1728⟩⟩, ⟨.forward,⟨86,864⟩⟩, ⟨.forward,⟨43,432⟩⟩, ⟨.forward,⟨65,648⟩⟩, ⟨.forward,⟨98,972⟩⟩, ⟨.forward,⟨49,486⟩⟩, ⟨.forward,⟨74,729⟩⟩, ⟨.drop ⟨2,27⟩,⟨8,81⟩⟩]⟩,
  ⟨⟨25,128⟩,false,⟨65,324⟩,
   [⟨.forward,⟨1043,5184⟩⟩, ⟨.forward,⟨1565,7776⟩⟩, ⟨.forward,⟨2348,11664⟩⟩, ⟨.forward,⟨1174,5832⟩⟩, ⟨.forward,⟨587,2916⟩⟩, ⟨.drop ⟨21,108⟩,⟨65,324⟩⟩],
   [⟨.forward,⟨116,576⟩⟩, ⟨.forward,⟨58,288⟩⟩, ⟨.forward,⟨29,144⟩⟩, ⟨.backward,⟨19,96⟩⟩, ⟨.backward,⟨38,192⟩⟩, ⟨.lift ⟨12,64⟩,⟨344,1728⟩⟩, ⟨.forward,⟨172,864⟩⟩, ⟨.forward,⟨86,432⟩⟩, ⟨.forward,⟨43,216⟩⟩, ⟨.forward,⟨65,324⟩⟩]⟩,
  ⟨⟨25,128⟩,true,⟨65,324⟩,
   [⟨.forward,⟨116,576⟩⟩, ⟨.forward,⟨58,288⟩⟩, ⟨.forward,⟨29,144⟩⟩, ⟨.backward,⟨19,96⟩⟩, ⟨.backward,⟨38,192⟩⟩, ⟨.lift ⟨12,64⟩,⟨344,1728⟩⟩, ⟨.forward,⟨172,864⟩⟩, ⟨.forward,⟨86,432⟩⟩, ⟨.forward,⟨43,216⟩⟩, ⟨.forward,⟨65,324⟩⟩],
   [⟨.forward,⟨1043,5184⟩⟩, ⟨.forward,⟨1565,7776⟩⟩, ⟨.forward,⟨2348,11664⟩⟩, ⟨.forward,⟨1174,5832⟩⟩, ⟨.forward,⟨587,2916⟩⟩, ⟨.drop ⟨21,108⟩,⟨65,324⟩⟩]⟩,
  ⟨⟨27,128⟩,true,⟨35,162⟩,
   [⟨.forward,⟨125,576⟩⟩, ⟨.forward,⟨188,864⟩⟩, ⟨.forward,⟨94,432⟩⟩, ⟨.forward,⟨47,216⟩⟩, ⟨.backward,⟨31,144⟩⟩, ⟨.backward,⟨62,288⟩⟩, ⟨.lift ⟨20,96⟩,⟨560,2592⟩⟩, ⟨.forward,⟨280,1296⟩⟩, ⟨.forward,⟨140,648⟩⟩, ⟨.forward,⟨70,324⟩⟩, ⟨.forward,⟨35,162⟩⟩],
   [⟨.forward,⟨1124,5184⟩⟩, ⟨.forward,⟨562,2592⟩⟩, ⟨.forward,⟨281,1296⟩⟩, ⟨.forward,⟨422,1944⟩⟩, ⟨.forward,⟨211,972⟩⟩, ⟨.forward,⟨317,1458⟩⟩, ⟨.drop ⟨11,54⟩,⟨35,162⟩⟩]⟩,
  ⟨⟨38,128⟩,true,⟨8,27⟩,
   [⟨.forward,⟨58,192⟩⟩, ⟨.forward,⟨29,96⟩⟩, ⟨.forward,⟨44,144⟩⟩, ⟨.forward,⟨22,72⟩⟩, ⟨.forward,⟨11,36⟩⟩, ⟨.backward,⟨7,24⟩⟩, ⟨.backward,⟨14,48⟩⟩, ⟨.lift ⟨4,16⟩,⟨128,432⟩⟩, ⟨.forward,⟨64,216⟩⟩, ⟨.forward,⟨32,108⟩⟩, ⟨.forward,⟨16,54⟩⟩, ⟨.forward,⟨8,27⟩⟩],
   [⟨.forward,⟨523,1728⟩⟩, ⟨.forward,⟨785,2592⟩⟩, ⟨.forward,⟨1178,3888⟩⟩, ⟨.forward,⟨589,1944⟩⟩, ⟨.forward,⟨884,2916⟩⟩, ⟨.drop ⟨32,108⟩,⟨98,324⟩⟩, ⟨.forward,⟨49,162⟩⟩, ⟨.forward,⟨74,243⟩⟩, ⟨.drop ⟨2,9⟩,⟨8,27⟩⟩]⟩,
  ⟨⟨43,128⟩,false,⟨332,972⟩,
   [⟨.forward,⟨1772,5184⟩⟩, ⟨.forward,⟨886,2592⟩⟩, ⟨.forward,⟨443,1296⟩⟩, ⟨.backward,⟨295,864⟩⟩, ⟨.backward,⟨590,1728⟩⟩, ⟨.lift ⟨196,576⟩,⟨5312,15552⟩⟩, ⟨.forward,⟨2656,7776⟩⟩, ⟨.forward,⟨1328,3888⟩⟩, ⟨.forward,⟨664,1944⟩⟩, ⟨.forward,⟨332,972⟩⟩],
   [⟨.forward,⟨197,576⟩⟩, ⟨.forward,⟨296,864⟩⟩, ⟨.forward,⟨148,432⟩⟩, ⟨.forward,⟨74,216⟩⟩, ⟨.backward,⟨49,144⟩⟩, ⟨.backward,⟨98,288⟩⟩, ⟨.lift ⟨32,96⟩,⟨884,2592⟩⟩, ⟨.forward,⟨442,1296⟩⟩, ⟨.forward,⟨221,648⟩⟩, ⟨.forward,⟨332,972⟩⟩]⟩,
  ⟨⟨43,128⟩,true,⟨83,243⟩,
   [⟨.forward,⟨197,576⟩⟩, ⟨.forward,⟨296,864⟩⟩, ⟨.forward,⟨148,432⟩⟩, ⟨.forward,⟨74,216⟩⟩, ⟨.backward,⟨49,144⟩⟩, ⟨.backward,⟨98,288⟩⟩, ⟨.lift ⟨32,96⟩,⟨884,2592⟩⟩, ⟨.forward,⟨442,1296⟩⟩, ⟨.forward,⟨221,648⟩⟩, ⟨.forward,⟨332,972⟩⟩, ⟨.forward,⟨166,486⟩⟩, ⟨.forward,⟨83,243⟩⟩],
   [⟨.forward,⟨1772,5184⟩⟩, ⟨.forward,⟨886,2592⟩⟩, ⟨.forward,⟨443,1296⟩⟩, ⟨.forward,⟨665,1944⟩⟩, ⟨.forward,⟨998,2916⟩⟩, ⟨.forward,⟨499,1458⟩⟩, ⟨.forward,⟨749,2187⟩⟩, ⟨.drop ⟨27,81⟩,⟨83,243⟩⟩]⟩]
theorem chunk0OK : chunk0.all valid=true := by decide +kernel
def chunk1 : List Cert := [
  ⟨⟨44,128⟩,false,⟨226,648⟩,
   [⟨.forward,⟨604,1728⟩⟩, ⟨.forward,⟨302,864⟩⟩, ⟨.lift ⟨100,288⟩,⟨2720,7776⟩⟩, ⟨.forward,⟨1360,3888⟩⟩, ⟨.forward,⟨680,1944⟩⟩, ⟨.forward,⟨340,972⟩⟩, ⟨.forward,⟨170,486⟩⟩, ⟨.backward,⟨113,324⟩⟩, ⟨.backward,⟨226,648⟩⟩],
   [⟨.forward,⟨67,192⟩⟩, ⟨.forward,⟨101,288⟩⟩, ⟨.forward,⟨152,432⟩⟩, ⟨.forward,⟨76,216⟩⟩, ⟨.forward,⟨38,108⟩⟩, ⟨.backward,⟨25,72⟩⟩, ⟨.backward,⟨50,144⟩⟩, ⟨.lift ⟨16,48⟩,⟨452,1296⟩⟩, ⟨.forward,⟨226,648⟩⟩]⟩,
  ⟨⟨46,128⟩,false,⟨59,162⟩,
   [⟨.forward,⟨631,1728⟩⟩, ⟨.forward,⟨947,2592⟩⟩, ⟨.forward,⟨1421,3888⟩⟩, ⟨.forward,⟨2132,5832⟩⟩, ⟨.forward,⟨1066,2916⟩⟩, ⟨.forward,⟨533,1458⟩⟩, ⟨.drop ⟨19,54⟩,⟨59,162⟩⟩],
   [⟨.forward,⟨70,192⟩⟩, ⟨.forward,⟨35,96⟩⟩, ⟨.forward,⟨53,144⟩⟩, ⟨.forward,⟨80,216⟩⟩, ⟨.forward,⟨40,108⟩⟩, ⟨.forward,⟨20,54⟩⟩, ⟨.backward,⟨13,36⟩⟩, ⟨.backward,⟨26,72⟩⟩, ⟨.lift ⟨8,24⟩,⟨236,648⟩⟩, ⟨.forward,⟨118,324⟩⟩, ⟨.forward,⟨59,162⟩⟩]⟩,
  ⟨⟨46,128⟩,true,⟨59,162⟩,
   [⟨.forward,⟨70,192⟩⟩, ⟨.forward,⟨35,96⟩⟩, ⟨.forward,⟨53,144⟩⟩, ⟨.forward,⟨80,216⟩⟩, ⟨.forward,⟨40,108⟩⟩, ⟨.forward,⟨20,54⟩⟩, ⟨.backward,⟨13,36⟩⟩, ⟨.backward,⟨26,72⟩⟩, ⟨.lift ⟨8,24⟩,⟨236,648⟩⟩, ⟨.forward,⟨118,324⟩⟩, ⟨.forward,⟨59,162⟩⟩],
   [⟨.forward,⟨631,1728⟩⟩, ⟨.forward,⟨947,2592⟩⟩, ⟨.forward,⟨1421,3888⟩⟩, ⟨.forward,⟨2132,5832⟩⟩, ⟨.forward,⟨1066,2916⟩⟩, ⟨.forward,⟨533,1458⟩⟩, ⟨.drop ⟨19,54⟩,⟨59,162⟩⟩]⟩,
  ⟨⟨50,128⟩,false,⟨32,81⟩,
   [⟨.forward,⟨685,1728⟩⟩, ⟨.forward,⟨1028,2592⟩⟩, ⟨.forward,⟨514,1296⟩⟩, ⟨.forward,⟨257,648⟩⟩, ⟨.forward,⟨386,972⟩⟩, ⟨.forward,⟨193,486⟩⟩, ⟨.forward,⟨290,729⟩⟩, ⟨.drop ⟨10,27⟩,⟨32,81⟩⟩],
   [⟨.forward,⟨76,192⟩⟩, ⟨.forward,⟨38,96⟩⟩, ⟨.forward,⟨19,48⟩⟩, ⟨.forward,⟨29,72⟩⟩, ⟨.forward,⟨44,108⟩⟩, ⟨.forward,⟨22,54⟩⟩, ⟨.forward,⟨11,27⟩⟩, ⟨.backward,⟨7,18⟩⟩, ⟨.backward,⟨14,36⟩⟩, ⟨.lift ⟨4,12⟩,⟨128,324⟩⟩, ⟨.forward,⟨64,162⟩⟩, ⟨.forward,⟨32,81⟩⟩]⟩,
  ⟨⟨50,128⟩,true,⟨32,81⟩,
   [⟨.forward,⟨76,192⟩⟩, ⟨.forward,⟨38,96⟩⟩, ⟨.forward,⟨19,48⟩⟩, ⟨.forward,⟨29,72⟩⟩, ⟨.forward,⟨44,108⟩⟩, ⟨.forward,⟨22,54⟩⟩, ⟨.forward,⟨11,27⟩⟩, ⟨.backward,⟨7,18⟩⟩, ⟨.backward,⟨14,36⟩⟩, ⟨.lift ⟨4,12⟩,⟨128,324⟩⟩, ⟨.forward,⟨64,162⟩⟩, ⟨.forward,⟨32,81⟩⟩],
   [⟨.forward,⟨685,1728⟩⟩, ⟨.forward,⟨1028,2592⟩⟩, ⟨.forward,⟨514,1296⟩⟩, ⟨.forward,⟨257,648⟩⟩, ⟨.forward,⟨386,972⟩⟩, ⟨.forward,⟨193,486⟩⟩, ⟨.forward,⟨290,729⟩⟩, ⟨.drop ⟨10,27⟩,⟨32,81⟩⟩]⟩,
  ⟨⟨57,128⟩,true,⟨146,324⟩,
   [⟨.forward,⟨260,576⟩⟩, ⟨.forward,⟨130,288⟩⟩, ⟨.forward,⟨65,144⟩⟩, ⟨.backward,⟨43,96⟩⟩, ⟨.backward,⟨86,192⟩⟩, ⟨.lift ⟨28,64⟩,⟨776,1728⟩⟩, ⟨.forward,⟨388,864⟩⟩, ⟨.forward,⟨194,432⟩⟩, ⟨.forward,⟨97,216⟩⟩, ⟨.forward,⟨146,324⟩⟩],
   [⟨.forward,⟨2339,5184⟩⟩, ⟨.forward,⟨3509,7776⟩⟩, ⟨.forward,⟨5264,11664⟩⟩, ⟨.forward,⟨2632,5832⟩⟩, ⟨.forward,⟨1316,2916⟩⟩, ⟨.drop ⟨48,108⟩,⟨146,324⟩⟩]⟩,
  ⟨⟨59,128⟩,false,⟨302,648⟩,
   [⟨.forward,⟨2420,5184⟩⟩, ⟨.forward,⟨1210,2592⟩⟩, ⟨.forward,⟨605,1296⟩⟩, ⟨.forward,⟨908,1944⟩⟩, ⟨.forward,⟨454,972⟩⟩, ⟨.forward,⟨227,486⟩⟩, ⟨.backward,⟨151,324⟩⟩, ⟨.backward,⟨302,648⟩⟩],
   [⟨.forward,⟨269,576⟩⟩, ⟨.forward,⟨404,864⟩⟩, ⟨.forward,⟨202,432⟩⟩, ⟨.forward,⟨101,216⟩⟩, ⟨.backward,⟨67,144⟩⟩, ⟨.backward,⟨134,288⟩⟩, ⟨.lift ⟨44,96⟩,⟨1208,2592⟩⟩, ⟨.forward,⟨604,1296⟩⟩, ⟨.forward,⟨302,648⟩⟩]⟩,
  ⟨⟨59,128⟩,true,⟨302,648⟩,
   [⟨.forward,⟨269,576⟩⟩, ⟨.forward,⟨404,864⟩⟩, ⟨.forward,⟨202,432⟩⟩, ⟨.forward,⟨101,216⟩⟩, ⟨.backward,⟨67,144⟩⟩, ⟨.backward,⟨134,288⟩⟩, ⟨.lift ⟨44,96⟩,⟨1208,2592⟩⟩, ⟨.forward,⟨604,1296⟩⟩, ⟨.forward,⟨302,648⟩⟩],
   [⟨.forward,⟨2420,5184⟩⟩, ⟨.forward,⟨1210,2592⟩⟩, ⟨.forward,⟨605,1296⟩⟩, ⟨.forward,⟨908,1944⟩⟩, ⟨.forward,⟨454,972⟩⟩, ⟨.forward,⟨227,486⟩⟩, ⟨.backward,⟨151,324⟩⟩, ⟨.backward,⟨302,648⟩⟩]⟩]
theorem chunk1OK : chunk1.all valid=true := by decide +kernel
def chunk2 : List Cert := [
  ⟨⟨75,128⟩,false,⟨575,972⟩,
   [⟨.forward,⟨3068,5184⟩⟩, ⟨.forward,⟨1534,2592⟩⟩, ⟨.forward,⟨767,1296⟩⟩, ⟨.backward,⟨511,864⟩⟩, ⟨.backward,⟨1022,1728⟩⟩, ⟨.lift ⟨340,576⟩,⟨9200,15552⟩⟩, ⟨.forward,⟨4600,7776⟩⟩, ⟨.forward,⟨2300,3888⟩⟩, ⟨.forward,⟨1150,1944⟩⟩, ⟨.forward,⟨575,972⟩⟩],
   [⟨.forward,⟨341,576⟩⟩, ⟨.forward,⟨512,864⟩⟩, ⟨.forward,⟨256,432⟩⟩, ⟨.forward,⟨128,216⟩⟩, ⟨.backward,⟨85,144⟩⟩, ⟨.backward,⟨170,288⟩⟩, ⟨.lift ⟨56,96⟩,⟨1532,2592⟩⟩, ⟨.forward,⟨766,1296⟩⟩, ⟨.forward,⟨383,648⟩⟩, ⟨.forward,⟨575,972⟩⟩]⟩,
  ⟨⟨76,128⟩,true,⟨194,324⟩,
   [⟨.forward,⟨115,192⟩⟩, ⟨.forward,⟨173,288⟩⟩, ⟨.forward,⟨260,432⟩⟩, ⟨.forward,⟨130,216⟩⟩, ⟨.forward,⟨65,108⟩⟩, ⟨.backward,⟨43,72⟩⟩, ⟨.backward,⟨86,144⟩⟩, ⟨.lift ⟨28,48⟩,⟨776,1296⟩⟩, ⟨.forward,⟨388,648⟩⟩, ⟨.forward,⟨194,324⟩⟩],
   [⟨.forward,⟨1036,1728⟩⟩, ⟨.forward,⟨518,864⟩⟩, ⟨.forward,⟨259,432⟩⟩, ⟨.forward,⟨389,648⟩⟩, ⟨.forward,⟨584,972⟩⟩, ⟨.forward,⟨292,486⟩⟩, ⟨.forward,⟨146,243⟩⟩, ⟨.backward,⟨97,162⟩⟩, ⟨.backward,⟨194,324⟩⟩]⟩,
  ⟨⟨89,128⟩,false,⟨227,324⟩,
   [⟨.forward,⟨3635,5184⟩⟩, ⟨.forward,⟨5453,7776⟩⟩, ⟨.forward,⟨8180,11664⟩⟩, ⟨.forward,⟨4090,5832⟩⟩, ⟨.forward,⟨2045,2916⟩⟩, ⟨.drop ⟨75,108⟩,⟨227,324⟩⟩],
   [⟨.forward,⟨404,576⟩⟩, ⟨.forward,⟨202,288⟩⟩, ⟨.forward,⟨101,144⟩⟩, ⟨.backward,⟨67,96⟩⟩, ⟨.backward,⟨134,192⟩⟩, ⟨.lift ⟨44,64⟩,⟨1208,1728⟩⟩, ⟨.forward,⟨604,864⟩⟩, ⟨.forward,⟨302,432⟩⟩, ⟨.forward,⟨151,216⟩⟩, ⟨.forward,⟨227,324⟩⟩]⟩,
  ⟨⟨89,128⟩,true,⟨227,324⟩,
   [⟨.forward,⟨404,576⟩⟩, ⟨.forward,⟨202,288⟩⟩, ⟨.forward,⟨101,144⟩⟩, ⟨.backward,⟨67,96⟩⟩, ⟨.backward,⟨134,192⟩⟩, ⟨.lift ⟨44,64⟩,⟨1208,1728⟩⟩, ⟨.forward,⟨604,864⟩⟩, ⟨.forward,⟨302,432⟩⟩, ⟨.forward,⟨151,216⟩⟩, ⟨.forward,⟨227,324⟩⟩],
   [⟨.forward,⟨3635,5184⟩⟩, ⟨.forward,⟨5453,7776⟩⟩, ⟨.forward,⟨8180,11664⟩⟩, ⟨.forward,⟨4090,5832⟩⟩, ⟨.forward,⟨2045,2916⟩⟩, ⟨.drop ⟨75,108⟩,⟨227,324⟩⟩]⟩,
  ⟨⟨91,128⟩,false,⟨116,162⟩,
   [⟨.forward,⟨3716,5184⟩⟩, ⟨.forward,⟨1858,2592⟩⟩, ⟨.forward,⟨929,1296⟩⟩, ⟨.forward,⟨1394,1944⟩⟩, ⟨.forward,⟨697,972⟩⟩, ⟨.forward,⟨1046,1458⟩⟩, ⟨.drop ⟨38,54⟩,⟨116,162⟩⟩],
   [⟨.forward,⟨413,576⟩⟩, ⟨.forward,⟨620,864⟩⟩, ⟨.forward,⟨310,432⟩⟩, ⟨.forward,⟨155,216⟩⟩, ⟨.backward,⟨103,144⟩⟩, ⟨.backward,⟨206,288⟩⟩, ⟨.lift ⟨68,96⟩,⟨1856,2592⟩⟩, ⟨.forward,⟨928,1296⟩⟩, ⟨.forward,⟨464,648⟩⟩, ⟨.forward,⟨232,324⟩⟩, ⟨.forward,⟨116,162⟩⟩]⟩,
  ⟨⟨91,128⟩,true,⟨116,162⟩,
   [⟨.forward,⟨413,576⟩⟩, ⟨.forward,⟨620,864⟩⟩, ⟨.forward,⟨310,432⟩⟩, ⟨.forward,⟨155,216⟩⟩, ⟨.backward,⟨103,144⟩⟩, ⟨.backward,⟨206,288⟩⟩, ⟨.lift ⟨68,96⟩,⟨1856,2592⟩⟩, ⟨.forward,⟨928,1296⟩⟩, ⟨.forward,⟨464,648⟩⟩, ⟨.forward,⟨232,324⟩⟩, ⟨.forward,⟨116,162⟩⟩],
   [⟨.forward,⟨3716,5184⟩⟩, ⟨.forward,⟨1858,2592⟩⟩, ⟨.forward,⟨929,1296⟩⟩, ⟨.forward,⟨1394,1944⟩⟩, ⟨.forward,⟨697,972⟩⟩, ⟨.forward,⟨1046,1458⟩⟩, ⟨.drop ⟨38,54⟩,⟨116,162⟩⟩]⟩,
  ⟨⟨102,128⟩,true,⟨86,108⟩,
   [⟨.forward,⟨154,192⟩⟩, ⟨.forward,⟨77,96⟩⟩, ⟨.forward,⟨116,144⟩⟩, ⟨.forward,⟨58,72⟩⟩, ⟨.forward,⟨29,36⟩⟩, ⟨.backward,⟨19,24⟩⟩, ⟨.backward,⟨38,48⟩⟩, ⟨.lift ⟨12,16⟩,⟨344,432⟩⟩, ⟨.forward,⟨172,216⟩⟩, ⟨.forward,⟨86,108⟩⟩],
   [⟨.forward,⟨1387,1728⟩⟩, ⟨.forward,⟨2081,2592⟩⟩, ⟨.forward,⟨3122,3888⟩⟩, ⟨.forward,⟨1561,1944⟩⟩, ⟨.forward,⟨2342,2916⟩⟩, ⟨.drop ⟨86,108⟩,⟨260,324⟩⟩, ⟨.forward,⟨130,162⟩⟩, ⟨.forward,⟨65,81⟩⟩, ⟨.backward,⟨43,54⟩⟩, ⟨.backward,⟨86,108⟩⟩]⟩,
  ⟨⟨103,128⟩,false,⟨262,324⟩,
   [⟨.forward,⟨4202,5184⟩⟩, ⟨.forward,⟨2101,2592⟩⟩, ⟨.forward,⟨3152,3888⟩⟩, ⟨.forward,⟨1576,1944⟩⟩, ⟨.forward,⟨788,972⟩⟩, ⟨.forward,⟨394,486⟩⟩, ⟨.forward,⟨197,243⟩⟩, ⟨.backward,⟨131,162⟩⟩, ⟨.backward,⟨262,324⟩⟩],
   [⟨.forward,⟨467,576⟩⟩, ⟨.forward,⟨701,864⟩⟩, ⟨.forward,⟨1052,1296⟩⟩, ⟨.forward,⟨526,648⟩⟩, ⟨.forward,⟨263,324⟩⟩, ⟨.backward,⟨175,216⟩⟩, ⟨.backward,⟨350,432⟩⟩, ⟨.backward,⟨233,288⟩⟩, ⟨.backward,⟨155,192⟩⟩, ⟨.lift ⟨51,64⟩,⟨1397,1728⟩⟩, ⟨.forward,⟨2096,2592⟩⟩, ⟨.forward,⟨1048,1296⟩⟩, ⟨.forward,⟨524,648⟩⟩, ⟨.forward,⟨262,324⟩⟩]⟩]
theorem chunk2OK : chunk2.all valid=true := by decide +kernel
def chunk3 : List Cert := [
  ⟨⟨103,128⟩,true,⟨262,324⟩,
   [⟨.forward,⟨467,576⟩⟩, ⟨.forward,⟨701,864⟩⟩, ⟨.forward,⟨1052,1296⟩⟩, ⟨.forward,⟨526,648⟩⟩, ⟨.forward,⟨263,324⟩⟩, ⟨.backward,⟨175,216⟩⟩, ⟨.backward,⟨350,432⟩⟩, ⟨.backward,⟨233,288⟩⟩, ⟨.backward,⟨155,192⟩⟩, ⟨.lift ⟨51,64⟩,⟨1397,1728⟩⟩, ⟨.forward,⟨2096,2592⟩⟩, ⟨.forward,⟨1048,1296⟩⟩, ⟨.forward,⟨524,648⟩⟩, ⟨.forward,⟨262,324⟩⟩],
   [⟨.forward,⟨4202,5184⟩⟩, ⟨.forward,⟨2101,2592⟩⟩, ⟨.forward,⟨3152,3888⟩⟩, ⟨.forward,⟨1576,1944⟩⟩, ⟨.forward,⟨788,972⟩⟩, ⟨.forward,⟨394,486⟩⟩, ⟨.forward,⟨197,243⟩⟩, ⟨.backward,⟨131,162⟩⟩, ⟨.backward,⟨262,324⟩⟩]⟩,
  ⟨⟨107,128⟩,false,⟨545,648⟩,
   [⟨.forward,⟨4364,5184⟩⟩, ⟨.forward,⟨2182,2592⟩⟩, ⟨.forward,⟨1091,1296⟩⟩, ⟨.forward,⟨1637,1944⟩⟩, ⟨.forward,⟨2456,2916⟩⟩, ⟨.forward,⟨1228,1458⟩⟩, ⟨.forward,⟨614,729⟩⟩, ⟨.backward,⟨409,486⟩⟩, ⟨.backward,⟨818,972⟩⟩, ⟨.backward,⟨545,648⟩⟩],
   [⟨.forward,⟨485,576⟩⟩, ⟨.forward,⟨728,864⟩⟩, ⟨.forward,⟨364,432⟩⟩, ⟨.forward,⟨182,216⟩⟩, ⟨.backward,⟨121,144⟩⟩, ⟨.backward,⟨242,288⟩⟩, ⟨.lift ⟨80,96⟩,⟨2180,2592⟩⟩, ⟨.forward,⟨1090,1296⟩⟩, ⟨.forward,⟨545,648⟩⟩]⟩,
  ⟨⟨107,128⟩,true,⟨545,648⟩,
   [⟨.forward,⟨485,576⟩⟩, ⟨.forward,⟨728,864⟩⟩, ⟨.forward,⟨364,432⟩⟩, ⟨.forward,⟨182,216⟩⟩, ⟨.backward,⟨121,144⟩⟩, ⟨.backward,⟨242,288⟩⟩, ⟨.lift ⟨80,96⟩,⟨2180,2592⟩⟩, ⟨.forward,⟨1090,1296⟩⟩, ⟨.forward,⟨545,648⟩⟩],
   [⟨.forward,⟨4364,5184⟩⟩, ⟨.forward,⟨2182,2592⟩⟩, ⟨.forward,⟨1091,1296⟩⟩, ⟨.forward,⟨1637,1944⟩⟩, ⟨.forward,⟨2456,2916⟩⟩, ⟨.forward,⟨1228,1458⟩⟩, ⟨.forward,⟨614,729⟩⟩, ⟨.backward,⟨409,486⟩⟩, ⟨.backward,⟨818,972⟩⟩, ⟨.backward,⟨545,648⟩⟩]⟩,
  ⟨⟨108,128⟩,false,⟨550,648⟩,
   [⟨.forward,⟨1468,1728⟩⟩, ⟨.forward,⟨734,864⟩⟩, ⟨.lift ⟨244,288⟩,⟨6608,7776⟩⟩, ⟨.forward,⟨3304,3888⟩⟩, ⟨.forward,⟨1652,1944⟩⟩, ⟨.forward,⟨826,972⟩⟩, ⟨.forward,⟨413,486⟩⟩, ⟨.backward,⟨275,324⟩⟩, ⟨.backward,⟨550,648⟩⟩],
   [⟨.forward,⟨163,192⟩⟩, ⟨.forward,⟨245,288⟩⟩, ⟨.forward,⟨368,432⟩⟩, ⟨.forward,⟨184,216⟩⟩, ⟨.forward,⟨92,108⟩⟩, ⟨.backward,⟨61,72⟩⟩, ⟨.backward,⟨122,144⟩⟩, ⟨.lift ⟨40,48⟩,⟨1100,1296⟩⟩, ⟨.forward,⟨550,648⟩⟩]⟩,
  ⟨⟨110,128⟩,false,⟨140,162⟩,
   [⟨.forward,⟨1495,1728⟩⟩, ⟨.forward,⟨2243,2592⟩⟩, ⟨.forward,⟨3365,3888⟩⟩, ⟨.forward,⟨5048,5832⟩⟩, ⟨.forward,⟨2524,2916⟩⟩, ⟨.forward,⟨1262,1458⟩⟩, ⟨.drop ⟨46,54⟩,⟨140,162⟩⟩],
   [⟨.forward,⟨166,192⟩⟩, ⟨.forward,⟨83,96⟩⟩, ⟨.forward,⟨125,144⟩⟩, ⟨.forward,⟨188,216⟩⟩, ⟨.forward,⟨94,108⟩⟩, ⟨.forward,⟨47,54⟩⟩, ⟨.backward,⟨31,36⟩⟩, ⟨.backward,⟨62,72⟩⟩, ⟨.lift ⟨20,24⟩,⟨560,648⟩⟩, ⟨.forward,⟨280,324⟩⟩, ⟨.forward,⟨140,162⟩⟩]⟩,
  ⟨⟨110,128⟩,true,⟨140,162⟩,
   [⟨.forward,⟨166,192⟩⟩, ⟨.forward,⟨83,96⟩⟩, ⟨.forward,⟨125,144⟩⟩, ⟨.forward,⟨188,216⟩⟩, ⟨.forward,⟨94,108⟩⟩, ⟨.forward,⟨47,54⟩⟩, ⟨.backward,⟨31,36⟩⟩, ⟨.backward,⟨62,72⟩⟩, ⟨.lift ⟨20,24⟩,⟨560,648⟩⟩, ⟨.forward,⟨280,324⟩⟩, ⟨.forward,⟨140,162⟩⟩],
   [⟨.forward,⟨1495,1728⟩⟩, ⟨.forward,⟨2243,2592⟩⟩, ⟨.forward,⟨3365,3888⟩⟩, ⟨.forward,⟨5048,5832⟩⟩, ⟨.forward,⟨2524,2916⟩⟩, ⟨.forward,⟨1262,1458⟩⟩, ⟨.drop ⟨46,54⟩,⟨140,162⟩⟩]⟩,
  ⟨⟨111,128⟩,false,⟨212,243⟩,
   [⟨.forward,⟨4526,5184⟩⟩, ⟨.forward,⟨2263,2592⟩⟩, ⟨.forward,⟨3395,3888⟩⟩, ⟨.forward,⟨5093,5832⟩⟩, ⟨.forward,⟨7640,8748⟩⟩, ⟨.forward,⟨3820,4374⟩⟩, ⟨.forward,⟨1910,2187⟩⟩, ⟨.drop ⟨70,81⟩,⟨212,243⟩⟩],
   [⟨.forward,⟨503,576⟩⟩, ⟨.forward,⟨755,864⟩⟩, ⟨.forward,⟨1133,1296⟩⟩, ⟨.forward,⟨1700,1944⟩⟩, ⟨.forward,⟨850,972⟩⟩, ⟨.forward,⟨425,486⟩⟩, ⟨.backward,⟨283,324⟩⟩, ⟨.backward,⟨566,648⟩⟩, ⟨.backward,⟨377,432⟩⟩, ⟨.backward,⟨251,288⟩⟩, ⟨.lift ⟨83,96⟩,⟨2261,2592⟩⟩, ⟨.forward,⟨3392,3888⟩⟩, ⟨.forward,⟨1696,1944⟩⟩, ⟨.forward,⟨848,972⟩⟩, ⟨.forward,⟨424,486⟩⟩, ⟨.forward,⟨212,243⟩⟩]⟩,
  ⟨⟨111,128⟩,true,⟨212,243⟩,
   [⟨.forward,⟨503,576⟩⟩, ⟨.forward,⟨755,864⟩⟩, ⟨.forward,⟨1133,1296⟩⟩, ⟨.forward,⟨1700,1944⟩⟩, ⟨.forward,⟨850,972⟩⟩, ⟨.forward,⟨425,486⟩⟩, ⟨.backward,⟨283,324⟩⟩, ⟨.backward,⟨566,648⟩⟩, ⟨.backward,⟨377,432⟩⟩, ⟨.backward,⟨251,288⟩⟩, ⟨.lift ⟨83,96⟩,⟨2261,2592⟩⟩, ⟨.forward,⟨3392,3888⟩⟩, ⟨.forward,⟨1696,1944⟩⟩, ⟨.forward,⟨848,972⟩⟩, ⟨.forward,⟨424,486⟩⟩, ⟨.forward,⟨212,243⟩⟩],
   [⟨.forward,⟨4526,5184⟩⟩, ⟨.forward,⟨2263,2592⟩⟩, ⟨.forward,⟨3395,3888⟩⟩, ⟨.forward,⟨5093,5832⟩⟩, ⟨.forward,⟨7640,8748⟩⟩, ⟨.forward,⟨3820,4374⟩⟩, ⟨.forward,⟨1910,2187⟩⟩, ⟨.drop ⟨70,81⟩,⟨212,243⟩⟩]⟩]
theorem chunk3OK : chunk3.all valid=true := by decide +kernel
def chunk4 : List Cert := [
  ⟨⟨114,128⟩,false,⟨8,9⟩,
   [⟨.forward,⟨1549,1728⟩⟩, ⟨.forward,⟨2324,2592⟩⟩, ⟨.forward,⟨1162,1296⟩⟩, ⟨.forward,⟨581,648⟩⟩, ⟨.forward,⟨872,972⟩⟩, ⟨.forward,⟨436,486⟩⟩, ⟨.forward,⟨218,243⟩⟩, ⟨.backward,⟨145,162⟩⟩, ⟨.backward,⟨290,324⟩⟩, ⟨.drop ⟨10,12⟩,⟨32,36⟩⟩, ⟨.forward,⟨16,18⟩⟩, ⟨.forward,⟨8,9⟩⟩],
   [⟨.forward,⟨172,192⟩⟩, ⟨.forward,⟨86,96⟩⟩, ⟨.forward,⟨43,48⟩⟩, ⟨.forward,⟨65,72⟩⟩, ⟨.forward,⟨98,108⟩⟩, ⟨.forward,⟨49,54⟩⟩, ⟨.forward,⟨74,81⟩⟩, ⟨.drop ⟨2,3⟩,⟨8,9⟩⟩]⟩,
  ⟨⟨114,128⟩,true,⟨74,81⟩,
   [⟨.forward,⟨172,192⟩⟩, ⟨.forward,⟨86,96⟩⟩, ⟨.forward,⟨43,48⟩⟩, ⟨.forward,⟨65,72⟩⟩, ⟨.forward,⟨98,108⟩⟩, ⟨.forward,⟨49,54⟩⟩, ⟨.forward,⟨74,81⟩⟩],
   [⟨.forward,⟨1549,1728⟩⟩, ⟨.forward,⟨2324,2592⟩⟩, ⟨.forward,⟨1162,1296⟩⟩, ⟨.forward,⟨581,648⟩⟩, ⟨.forward,⟨872,972⟩⟩, ⟨.forward,⟨436,486⟩⟩, ⟨.forward,⟨218,243⟩⟩, ⟨.backward,⟨145,162⟩⟩, ⟨.backward,⟨290,324⟩⟩, ⟨.drop ⟨10,12⟩,⟨32,36⟩⟩, ⟨.forward,⟨16,18⟩⟩, ⟨.forward,⟨8,9⟩⟩, ⟨.lift ⟨2,3⟩,⟨74,81⟩⟩]⟩,
  ⟨⟨121,128⟩,true,⟨308,324⟩,
   [⟨.forward,⟨548,576⟩⟩, ⟨.forward,⟨274,288⟩⟩, ⟨.forward,⟨137,144⟩⟩, ⟨.backward,⟨91,96⟩⟩, ⟨.backward,⟨182,192⟩⟩, ⟨.lift ⟨60,64⟩,⟨1640,1728⟩⟩, ⟨.forward,⟨820,864⟩⟩, ⟨.forward,⟨410,432⟩⟩, ⟨.forward,⟨205,216⟩⟩, ⟨.forward,⟨308,324⟩⟩],
   [⟨.forward,⟨4931,5184⟩⟩, ⟨.forward,⟨7397,7776⟩⟩, ⟨.forward,⟨11096,11664⟩⟩, ⟨.forward,⟨5548,5832⟩⟩, ⟨.forward,⟨2774,2916⟩⟩, ⟨.drop ⟨102,108⟩,⟨308,324⟩⟩]⟩,
  ⟨⟨123,128⟩,false,⟨626,648⟩,
   [⟨.forward,⟨5012,5184⟩⟩, ⟨.forward,⟨2506,2592⟩⟩, ⟨.forward,⟨1253,1296⟩⟩, ⟨.forward,⟨1880,1944⟩⟩, ⟨.forward,⟨940,972⟩⟩, ⟨.forward,⟨470,486⟩⟩, ⟨.backward,⟨313,324⟩⟩, ⟨.backward,⟨626,648⟩⟩],
   [⟨.forward,⟨557,576⟩⟩, ⟨.forward,⟨836,864⟩⟩, ⟨.forward,⟨418,432⟩⟩, ⟨.forward,⟨209,216⟩⟩, ⟨.backward,⟨139,144⟩⟩, ⟨.backward,⟨278,288⟩⟩, ⟨.lift ⟨92,96⟩,⟨2504,2592⟩⟩, ⟨.forward,⟨1252,1296⟩⟩, ⟨.forward,⟨626,648⟩⟩]⟩,
  ⟨⟨123,128⟩,true,⟨626,648⟩,
   [⟨.forward,⟨557,576⟩⟩, ⟨.forward,⟨836,864⟩⟩, ⟨.forward,⟨418,432⟩⟩, ⟨.forward,⟨209,216⟩⟩, ⟨.backward,⟨139,144⟩⟩, ⟨.backward,⟨278,288⟩⟩, ⟨.lift ⟨92,96⟩,⟨2504,2592⟩⟩, ⟨.forward,⟨1252,1296⟩⟩, ⟨.forward,⟨626,648⟩⟩],
   [⟨.forward,⟨5012,5184⟩⟩, ⟨.forward,⟨2506,2592⟩⟩, ⟨.forward,⟨1253,1296⟩⟩, ⟨.forward,⟨1880,1944⟩⟩, ⟨.forward,⟨940,972⟩⟩, ⟨.forward,⟨470,486⟩⟩, ⟨.backward,⟨313,324⟩⟩, ⟨.backward,⟨626,648⟩⟩]⟩]
theorem chunk4OK : chunk4.all valid=true := by decide +kernel
def atlas : List Cert := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4
theorem atlasOK : atlas.all valid=true := by
  simp only [atlas,List.all_append,chunk0OK,chunk1OK,chunk2OK,chunk3OK,chunk4OK,Bool.and_self]
theorem count : atlas.length=37 := by decide +kernel
theorem exclude (c : Cert) (h : c∈atlas) (t : Nat) : ¬Minimal (c.root.at t) c.rev :=
  sound c (List.all_eq_true.mp atlasOK c h) t
end ShadowOrientedAtlas128Suffix
