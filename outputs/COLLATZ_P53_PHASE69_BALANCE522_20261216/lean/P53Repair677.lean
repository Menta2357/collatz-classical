import P53Scope322
import P53Calls345

namespace P53Repair677
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

def weights : List AutoRank.Sector := [⟨32,3,17179869184⟩,⟨256,199,68719476736⟩,⟨2048,341,557918780⟩,⟨2048,1075,63472558907⟩,⟨2048,7,16547492⟩,⟨2048,13,15553⟩,⟨2048,941,3⟩,⟨2048,21,72311⟩,⟨2048,25,558428⟩,⟨2048,1,13961946⟩,⟨2048,27,563126⟩,⟨2048,31,279369⟩,⟨2048,33,709996⟩,⟨2048,37,49710⟩,⟨2048,39,8730⟩,⟨2048,677,69052⟩]
def rows : List Four.Row := [⟨3123,6144,1349605,2654208⟩,⟨3123,6144,168699,331776⟩,⟨3123,6144,224929,442368⟩,⟨3123,6144,24991,49152⟩,⟨1075,18432,137737,2359296⟩,⟨1075,18432,77473,1327104⟩,⟨1075,18432,8607,147456⟩,⟨7219,18432,924169,2359296⟩,⟨7219,18432,519841,1327104⟩,⟨7219,18432,57759,147456⟩,⟨13363,55296,1710601,7077888⟩,⟨13363,55296,962209,3981312⟩,⟨13363,55296,106911,442368⟩,⟨31795,55296,4069897,7077888⟩,⟨31795,55296,2289313,3981312⟩,⟨31795,55296,254367,442368⟩,⟨50227,55296,1428697,1572864⟩,⟨50227,55296,1017109,1119744⟩,⟨50227,55296,1607283,1769472⟩,⟨5171,18432,1765387,6291456⟩,⟨5171,18432,3530713,12582912⟩,⟨5171,18432,837853,2985984⟩,⟨5171,18432,34909,124416⟩,⟨5171,18432,62059,221184⟩,⟨5171,18432,23269,82944⟩,⟨5171,18432,1765051,6291456⟩,⟨5171,18432,496417,1769472⟩,⟨5171,18432,220627,786432⟩,⟨17459,18432,11919367,12582912⟩,⟨17459,18432,4469745,4718592⟩,⟨17459,18432,10056927,10616832⟩,⟨17459,18432,2828509,2985984⟩,⟨17459,18432,117853,124416⟩,⟨17459,18432,186235,196608⟩,⟨29747,55296,19831,36864⟩,⟨29747,55296,317307,589824⟩,⟨48179,55296,32119,36864⟩,⟨48179,55296,513915,589824⟩,⟨11315,165888,40233,589824⟩,⟨11315,165888,214579,3145728⟩,⟨66611,165888,44407,110592⟩,⟨66611,165888,710523,1769472⟩,⟨121907,165888,81271,110592⟩,⟨121907,165888,1300347,1769472⟩,⟨8533,24576,51207,147456⟩,⟨8533,24576,129619,373248⟩,⟨8533,24576,1843467,5308416⟩,⟨8533,24576,4369675,12582912⟩,⟨8533,24576,38401,110592⟩,⟨8533,24576,3276949,9437184⟩,⟨8533,24576,4915453,14155776⟩,⟨8533,24576,656133,1889568⟩,⟨8533,24576,1638483,4718592⟩,⟨20821,24576,124935,147456⟩,⟨20821,24576,316243,373248⟩,⟨20821,24576,499737,589824⟩,⟨20821,24576,79059,93312⟩,⟨341,12288,769,27648⟩,⟨341,12288,65685,2359296⟩,⟨4437,12288,9985,27648⟩,⟨4437,12288,852117,2359296⟩,⟨6485,8192,8209,10368⟩,⟨6485,8192,131355,165888⟩,⟨6485,8192,1401127,1769472⟩,⟨6485,8192,58377,73728⟩,⟨6485,8192,311347,393216⟩,⟨10581,16384,35719,55296⟩,⟨10581,16384,1285909,1990656⟩,⟨10581,16384,241107,373248⟩,⟨10581,16384,47623,73728⟩,⟨10581,16384,380989,589824⟩,⟨18773,196608,21121,221184⟩,⟨18773,196608,112641,1179648⟩,⟨18773,196608,2027551,21233664⟩,⟨18773,196608,2703399,28311552⟩,⟨18773,196608,1351653,14155776⟩,⟨18773,196608,47517,497664⟩,⟨18773,196608,37543,393216⟩,⟨84309,196608,1011763,2359296⟩,⟨84309,196608,21584347,50331648⟩,⟨84309,196608,8094163,18874368⟩,⟨149845,196608,168577,221184⟩,⟨149845,196608,38360497,50331648⟩,⟨149845,196608,61446099,80621568⟩,⟨149845,196608,1706835,2239488⟩,⟨149845,196608,19180243,25165824⟩,⟨51541,196608,57985,221184⟩,⟨51541,196608,824665,3145728⟩,⟨51541,196608,7421991,28311552⟩,⟨51541,196608,4831,18432⟩,⟨51541,196608,38653,147456⟩,⟨51541,196608,12883,49152⟩,⟨117077,196608,131713,221184⟩,⟨117077,196608,5619729,9437184⟩,⟨117077,196608,2667175,4478976⟩,⟨117077,196608,8429541,14155776⟩,⟨117077,196608,296349,497664⟩,⟨117077,196608,234151,393216⟩,⟨182613,589824,205441,663552⟩,⟨182613,589824,8765457,28311552⟩,⟨182613,589824,4160167,13436928⟩,⟨182613,589824,17119,55296⟩,⟨182613,589824,136957,442368⟩,⟨182613,589824,45651,147456⟩,⟨379221,589824,426625,663552⟩,⟨379221,589824,18202641,28311552⟩,⟨379221,589824,8639143,13436928⟩,⟨379221,589824,35551,55296⟩,⟨379221,589824,284413,442368⟩,⟨379221,589824,94803,147456⟩,⟨575829,589824,1535545,1572864⟩,⟨3,192,7,384⟩,⟨3,192,61,3072⟩,⟨67,576,92689,786432⟩,⟨67,576,104275,884736⟩,⟨67,576,4887,41472⟩,⟨67,576,26067,221184⟩,⟨67,576,1447,12288⟩,⟨67,576,11581,98304⟩,⟨259,576,519,1152⟩,⟨259,576,9355,20736⟩,⟨259,576,7185241,15925248⟩,⟨259,576,168403,373248⟩,⟨259,576,88699,196608⟩,⟨259,576,1419193,3145728⟩,⟨451,576,38557,49152⟩,⟨451,576,173509,221184⟩,⟨451,576,1388077,1769472⟩,⟨451,576,12492699,15925248⟩,⟨451,576,1421391517,1811939328⟩,⟨451,576,57566356465,73383542784⟩,⟨451,576,921061703451,1174136684544⟩,⟨451,576,129524302047,165112971264⟩,⟨451,576,690796277587,880602513408⟩,⟨451,576,32381075511,41278242816⟩,⟨451,576,172699069395,220150628352⟩,⟨451,576,4797196371,6115295232⟩,⟨451,576,4264174545,5435817984⟩,⟨451,576,115132712733,146767085568⟩,⟨451,576,51170094547,65229815808⟩,⟨451,576,115665,147456⟩,⟨451,576,3122973,3981312⟩,⟨451,576,1387987,1769472⟩,⟨99,576,51121,294912⟩,⟨99,576,460095,2654208⟩,⟨99,576,817945,4718592⟩,⟨99,576,655095,3779136⟩,⟨99,576,1635891,9437184⟩,⟨99,576,6211321,35831808⟩,⟨99,576,1035219,5971968⟩,⟨99,576,28755,165888⟩,⟨99,576,17035,98304⟩,⟨99,576,57495,331776⟩,⟨99,576,306643,1769472⟩,⟨163,576,13981,49152⟩,⟨163,576,566257,1990656⟩,⟨163,576,9060123,31850496⟩,⟨163,576,1274079,4478976⟩,⟨163,576,6795091,23887872⟩,⟨163,576,318519,1119744⟩,⟨163,576,1698771,5971968⟩,⟨163,576,47187,165888⟩,⟨163,576,41937,147456⟩,⟨163,576,1132317,3981312⟩,⟨163,576,503251,1769472⟩,⟨291,576,28017,55296⟩,⟨291,576,398473,786432⟩,⟨291,576,796939,1572864⟩,⟨291,576,149413,294912⟩,⟨291,576,1792953,3538944⟩,⟨291,576,99607,196608⟩,⟨291,576,896469,1769472⟩,⟨291,576,2017053,3981312⟩,⟨291,576,896467,1769472⟩,⟨355,576,1897,3072⟩,⟨355,576,15181,24576⟩,⟨355,576,409905,663552⟩,⟨355,576,5829769,9437184⟩,⟨355,576,2914873,4718592⟩,⟨355,576,2459421,3981312⟩,⟨355,576,1093075,1769472⟩,⟨483,576,10321,12288⟩,⟨483,576,185791,221184⟩,⟨483,576,2972667,3538944⟩,⟨483,576,23223,27648⟩,⟨483,576,123859,147456⟩,⟨483,576,247717,294912⟩,⟨483,576,1114725,1327104⟩,⟨483,576,5945203,7077888⟩,⟨483,576,1981725,2359296⟩,⟨483,576,1486293,1769472⟩,⟨483,576,3344157,3981312⟩,⟨483,576,1486291,1769472⟩,⟨547,576,93499,98304⟩,⟨547,576,4487995,4718592⟩,⟨547,576,631123,663552⟩,⟨547,576,70123,73728⟩,⟨547,576,420741,442368⟩,⟨547,576,2243955,2359296⟩,⟨547,576,140241,147456⟩,⟨547,576,3786525,3981312⟩,⟨547,576,1682899,1769472⟩,⟨199,256,99,128⟩,⟨2503,6912,53413,147456⟩,⟨2503,6912,480723,1327104⟩,⟨7,262144,1,55296⟩,⟨7,262144,31,995328⟩,⟨6151,131072,1297,27648⟩,⟨6151,131072,11679,248832⟩,⟨8199,32768,1729,6912⟩,⟨8199,32768,13837,55296⟩,⟨9223372036757920685,9223372036854775808,369768517786189873,369768517790072832⟩,⟨125725136747920421460999702454947064454061,125725136747920421460999702454947161309184,8621666959624149980193489071536380487453,8621666959624149980193489071536387129344⟩,⟨25159693,50331648,1889107,3779136⟩,⟨50325517,100663296,3778675,7558272⟩,⟨100657165,201326592,7557811,15116544⟩,⟨201320461,402653184,15116083,30233088⟩,⟨805300237,805306368,60465715,60466176⟩,⟨402647053,1610612736,30232627,120932352⟩,⟨1207953421,1610612736,11609446921,15479341056⟩,⟨1207953421,1610612736,6530313889,8707129344⟩,⟨1207953421,1610612736,725590431,967458816⟩,⟨12576781,100663296,1888647,15116544⟩,⟨163571725,201326592,24563463,30233088⟩,⟨62908429,402653184,9446919,60466176⟩,⟨666888205,805306368,100146183,120932352⟩,⟨264235021,805306368,5713921137,17414258688⟩,⟨264235021,805306368,231413806075,705277476864⟩,⟨264235021,805306368,1607040319,4897760256⟩,⟨264235021,805306368,731381905381,2229025112064⟩,⟨264235021,805306368,11427842269,34828517376⟩,⟨12576781,50331648,33995659,136048896⟩,⟨12576781,50331648,26108666713,104485552128⟩,⟨12576781,50331648,611921875,2448880128⟩,⟨12576781,50331648,322329211,1289945088⟩,⟨12576781,50331648,5157267385,20639121408⟩,⟨37742605,50331648,483650875,644972544⟩,⟨37742605,50331648,23215242043,30958682112⟩,⟨37742605,50331648,3264643411,4353564672⟩,⟨37742605,50331648,362738155,483729408⟩,⟨37742605,50331648,2176428933,2902376448⟩,⟨37742605,50331648,11607620979,15479341056⟩,⟨37742605,50331648,725476305,967458816⟩,⟨37742605,50331648,19587860253,26121388032⟩,⟨37742605,50331648,8705715667,11609505792⟩,⟨13,2048,1345,196608⟩,⟨13,2048,24223,3538944⟩,⟨13,2048,2269,331776⟩,⟨13,2048,93,13824⟩,⟨125725136747920421460999702454947064454061,125725136747920421460999702454947161309184,48442178143512370807781249982185205043359,48442178143512370807781249982185242361856⟩,⟨125725136747920421460999702454947064454061,125725136747920421460999702454947161309184,5040368888782875344934003960956932374571,5040368888782875344934003960956936257536⟩,⟨21,2048,2161,196608⟩,⟨21,2048,276697,25165824⟩,⟨21,2048,32829,2985984⟩,⟨21,2048,12967,1179648⟩,⟨21,2048,1617,147456⟩,⟨21,2048,14559,1327104⟩,⟨21,2048,807,73728⟩,⟨21,2048,9693,884736⟩,⟨21,2048,1813,165888⟩,⟨21,2048,339,31104⟩,⟨21,2048,265,24576⟩,⟨21,2048,16149,1492992⟩,⟨21,2048,153109,14155776⟩,⟨21,2048,17011,1572864⟩,⟨25,2048,985,73728⟩,⟨25,2048,4435,331776⟩,⟨25,2048,10507,786432⟩,⟨25,2048,166873,12582912⟩,⟨25,2048,2534395,191102976⟩,⟨25,2048,26397,1990656⟩,⟨25,2048,11731,884736⟩,⟨25,2048,157,12288⟩,⟨25,2048,265,20736⟩,⟨25,2048,20155,1572864⟩,⟨25,2048,5035,393216⟩,⟨25,2048,322225,25165824⟩,⟨25,2048,50973,3981312⟩,⟨25,2048,60411,4718592⟩,⟨25,2048,1857,147456⟩,⟨25,2048,9907,786432⟩,⟨25,2048,4179,331776⟩,⟨1,6144,37,98304⟩,⟨1,6144,339,884736⟩,⟨1,6144,73,196608⟩,⟨1,6144,14203,37748736⟩,⟨1,6144,93,248832⟩,⟨1,6144,61,165888⟩,⟨1,6144,139,393216⟩,⟨1,6144,4953,14155776⟩,⟨1,6144,1081,3145728⟩,⟨1,6144,1617,4718592⟩,⟨1,6144,3727389,10871635968⟩,⟨1,6144,601,1769472⟩,⟨1,6144,38497,113246208⟩,⟨1,6144,1597,4718592⟩,⟨1,6144,43,147456⟩,⟨1,6144,349,1179648⟩,⟨1,6144,85,294912⟩,⟨2049,6144,131185,393216⟩,⟨2049,6144,1049485,3145728⟩,⟨2049,6144,33583525,100663296⟩,⟨2049,6144,3542011,10616832⟩,⟨27,2048,1345,98304⟩,⟨27,2048,2756167,201326592⟩,⟨27,2048,3027,221184⟩,⟨27,2048,4033,294912⟩,⟨27,2048,6045,442368⟩,⟨27,2048,687865,50331648⟩,⟨27,2048,435289,31850496⟩,⟨27,2048,2751451,201326592⟩,⟨31,4096,9177,1179648⟩,⟨31,4096,69693,8957952⟩,⟨31,4096,1566229,201326592⟩,⟨31,4096,763,98304⟩,⟨33,2048,625,36864⟩,⟨33,2048,213589,12582912⟩,⟨33,2048,351,20736⟩,⟨33,2048,1875,110592⟩,⟨33,2048,22501,1327104⟩,⟨33,2048,2811,165888⟩,⟨33,2048,3745,221184⟩,⟨33,2048,415,24576⟩,⟨33,2048,4953,294912⟩,⟨33,2048,115,6912⟩,⟨33,2048,2449,147456⟩,⟨33,2048,4233189,254803968⟩,⟨33,2048,418087,25165824⟩,⟨33,2048,811,49152⟩,⟨33,2048,2739,165888⟩,⟨33,2048,19477,1179648⟩,⟨37,6144,19417,3145728⟩,⟨37,6144,331771,53747712⟩,⟨37,6144,1819,294912⟩,⟨37,6144,12283,1990656⟩,⟨37,6144,907,147456⟩,⟨37,6144,7261,1179648⟩,⟨37,6144,2721,442368⟩,⟨2085,6144,4171,12288⟩,⟨2085,6144,14079,41472⟩,⟨2085,6144,4271893,12582912⟩,⟨2085,6144,100117,294912⟩,⟨39,2048,2881,147456⟩,⟨39,2048,23053,1179648⟩,⟨39,2048,2877,147456⟩,⟨39,2048,61369,3145728⟩,⟨7,2048,1137,294912⟩,⟨7,2048,48541,12582912⟩,⟨7,2048,46075,11943936⟩,⟨7,2048,319,82944⟩,⟨7,2048,145381,37748736⟩,⟨7,2048,2269,589824⟩,⟨2725,6144,348913,786432⟩,⟨2725,6144,1570111,3538944⟩,⟨2725,6144,7065501,15925248⟩,⟨2725,6144,33495649,75497472⟩,⟨2725,6144,2093473,4718592⟩,⟨2725,6144,2791291,6291456⟩,⟨2725,6144,147193,331776⟩,⟨4773,6144,9547,12288⟩,⟨4773,6144,76381,98304⟩,⟨4773,6144,229141,294912⟩]

def rank := AutoRank.rank weights
theorem checked : rows.all (AutoRank.check weights) = true := by decide +kernel
theorem wf : WellFounded (AutoRank.Edge rows) := AutoRank.wellFounded checked

def Allowed (j : Nat) : Prop :=
  P53Local345.Allowed j ∧ j%2048≠39 ∧ j%2048≠677
def IH (a : Nat) := ∀ j, Allowed j → 4096 * rank j < 729 * rank a → Transfer j

theorem pay {a j : Nat} (ih : IH a) (flex : P53Flex.FlexSafe j)
    (off : PhaseSeven.Off j) (n941 : j%2048≠941) (n283 : j%2048≠283)
    (n13 : j%2048≠13) (n21 : j%2048≠21) (n25 : j%2048≠25)
    (n1 : j%2048≠1) (n27 : j%2048≠27) (n31 : j%2048≠31)
    (n33 : j%2048≠33) (n37 : j%2048≠37) (n39 : j%2048≠39) (n677 : j%2048≠677)
    (e : AutoRank.Edge rows j a) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have ok : P53Phase25.Allowed j :=
    ⟨⟨⟨P53Flex.uOfFlex flex ng direct fav,off,n941,n283⟩,n13⟩,n21,n25⟩
  have ok2 : P53Local322.Allowed j := ⟨ok,fun h => h.elim n1 (fun f => f.elim n27 n31)⟩
  exact ih j ⟨⟨ok2,n33,n37⟩,n39,n677⟩ (AutoRank.contraction checked e)

theorem path0_0 (t : Nat) :
    Path (X (7+2048*t)) 3 (80+20736*t) 3 19 "OOO" := by
  have base : Path 23 3 80 3 19 "OOO" := by
    unfold Path; decide +kernel
  rw [show X (7+2048*t)=23+6144*t by unfold X; omega]
  exact liftAffine (z:=768) base (by decide) (by decide) t

theorem path0_1 (t : Nat) :
    Path (X (1137+294912*t)) 7 (80+20736*t) 1 1 "OEEEEEE" := by
  have base : Path 3413 7 80 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (1137+294912*t)=3413+884736*t by unfold X; omega]
  exact liftAffine (z:=6912) base (by decide) (by decide) t

theorem path0_2 (t : Nat) :
    Path (Y (1137+294912*t)) 13 (664301+172186884*t) 11 175099 "OOOOOOOOOOOEE" := by
  have base : Path 30719 13 664301 11 175099 "OOOOOOOOOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (1137+294912*t)=30719+7962624*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem path0_3 (t : Nat) :
    Path (X (48541+12582912*t)) 20 (664301+172186884*t) 14 50224751 "OEOOEEEEOOOOOOOOOOEO" := by
  have base : Path 145625 20 664301 14 50224751 "OEOOEEEEOOOOOOOOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (48541+12582912*t)=145625+37748736*t by unfold X; omega]
  exact liftAffine (z:=36) base (by decide) (by decide) t

theorem path0_4 (t : Nat) :
    Path (Y (48541+12582912*t)) 22 (18452+4782969*t) 10 2083685 "OOEEEEOOEEOEOOEOOEEOEE" := by
  have base : Path 1310627 22 18452 10 2083685 "OOEEEEOOEEOEOOEOOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (48541+12582912*t)=1310627+339738624*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path0_5 (t : Nat) :
    Path (X (46075+11943936*t)) 14 (18452+4782969*t) 7 15119 "OOEEOEOOEOEEEO" := by
  have base : Path 138227 14 18452 7 15119 "OOEEOEOOEOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (46075+11943936*t)=138227+35831808*t by unfold X; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem path0_6 (t : Nat) :
    Path (Y (46075+11943936*t)) 10 (10934+2834352*t) 2 11 "OEEOEEEEEE" := by
  have base : Path 1244045 10 10934 2 11 "OEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (46075+11943936*t)=1244045+322486272*t by unfold Y; omega]
  exact liftAffine (z:=314928) base (by decide) (by decide) t

theorem path0_7 (t : Nat) :
    Path (X (319+82944*t)) 6 (10934+2834352*t) 6 665 "OOOOOO" := by
  have base : Path 959 6 10934 6 665 "OOOOOO" := by
    unfold Path; decide +kernel
  rw [show X (319+82944*t)=959+248832*t by unfold X; omega]
  exact liftAffine (z:=3888) base (by decide) (by decide) t

theorem path0_8 (t : Nat) :
    Path (Y (319+82944*t)) 10 (683+177147*t) 4 119 "OEOOEOEEEE" := by
  have base : Path 8633 10 683 4 119 "OEOOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (319+82944*t)=8633+2239488*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem path0_9 (t : Nat) :
    Path (X (145381+37748736*t)) 22 (683+177147*t) 8 3162287 "OEOEEEOEEEEEOOEOOEEEEO" := by
  have base : Path 436145 22 683 8 3162287 "OEOEEEOEEEEEOOEOOEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (145381+37748736*t)=436145+113246208*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem path0_10 (t : Nat) :
    Path (Y (145381+37748736*t)) 20 (2729+708588*t) 6 15101 "OOEOOEEEEEEOEOEEEEEE" := by
  have base : Path 3925307 20 2729 6 15101 "OOEOOEEEEEEOEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (145381+37748736*t)=3925307+1019215872*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem path0_11 (t : Nat) :
    Path (X (2269+589824*t)) 14 (2729+708588*t) 8 38087 "OEOOEEOEOOEOEO" := by
  have base : Path 6809 14 2729 8 38087 "OEOOEEOEOOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (2269+589824*t)=6809+1769472*t by unfold X; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

theorem path0_12 (t : Nat) :
    Path (Y (2269+589824*t)) 14 (101+26244*t) 3 143 "OOEEEEEOEEEEEE" := by
  have base : Path 61283 14 101 3 143 "OOEEEEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (2269+589824*t)=61283+15925248*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem path0_13 (t : Nat) :
    Path (Y (7+2048*t)) 9 (101+26244*t) 5 925 "OEOEEOOEO" := by
  have base : Path 209 9 101 5 925 "OEOEEOOEO" := by
    unfold Path; decide +kernel
  rw [show Y (7+2048*t)=209+55296*t by unfold Y; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

theorem branch0 (t : Nat) (ih : IH (7+2048*t)) : Transfer (7+2048*t) := by
  intro hx
  have x0 := (P53Three.meeting (path0_0 t) (path0_1 t)).mp hx
  have y0 : Converges (Y (1137+294912*t)) := by
    have e : AutoRank.Edge rows (1137+294912*t) (7+2048*t) :=
      ⟨⟨7,2048,1137,294912⟩,List.mem_of_getElem? (i:=346) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 1137 294912 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e x0
  have x1 := (P53Three.meeting (path0_2 t) (path0_3 t)).mp y0
  have y1 : Converges (Y (48541+12582912*t)) := by
    have e : AutoRank.Edge rows (48541+12582912*t) (7+2048*t) :=
      ⟨⟨7,2048,48541,12582912⟩,List.mem_of_getElem? (i:=347) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 48541 12582912 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e x1
  have x2 := (P53Three.meeting (path0_4 t) (path0_5 t)).mp y1
  have y2 : Converges (Y (46075+11943936*t)) := by
    have e : AutoRank.Edge rows (46075+11943936*t) (7+2048*t) :=
      ⟨⟨7,2048,46075,11943936⟩,List.mem_of_getElem? (i:=348) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 46075 11943936 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e x2
  have x3 := (P53Three.meeting (path0_6 t) (path0_7 t)).mp y2
  have y3 : Converges (Y (319+82944*t)) := by
    have e : AutoRank.Edge rows (319+82944*t) (7+2048*t) :=
      ⟨⟨7,2048,319,82944⟩,List.mem_of_getElem? (i:=349) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 319 82944 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e x3
  have x4 := (P53Three.meeting (path0_8 t) (path0_9 t)).mp y3
  have y4 : Converges (Y (145381+37748736*t)) := by
    have e : AutoRank.Edge rows (145381+37748736*t) (7+2048*t) :=
      ⟨⟨7,2048,145381,37748736⟩,List.mem_of_getElem? (i:=350) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 145381 37748736 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e x4
  have x5 := (P53Three.meeting (path0_10 t) (path0_11 t)).mp y4
  have y5 : Converges (Y (2269+589824*t)) := by
    have e : AutoRank.Edge rows (2269+589824*t) (7+2048*t) :=
      ⟨⟨7,2048,2269,589824⟩,List.mem_of_getElem? (i:=351) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 2269 589824 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e x5
  exact (P53Three.meeting (path0_12 t) (path0_13 t)).mp y5

theorem path1_0 (t : Nat) :
    Path (X (2725+6144*t)) 3 (9200+20736*t) 2 7 "OEO" := by
  have base : Path 8177 3 9200 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (2725+6144*t)=8177+18432*t by unfold X; omega]
  exact liftAffine (z:=2304) base (by decide) (by decide) t

theorem path1_1 (t : Nat) :
    Path (X (348913+786432*t)) 10 (9200+20736*t) 2 131 "OEEEEEEOEE" := by
  have base : Path 1046741 10 9200 2 131 "OEEEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show X (348913+786432*t)=1046741+2359296*t by unfold X; omega]
  exact liftAffine (z:=2304) base (by decide) (by decide) t

theorem path1_2 (t : Nat) :
    Path (Y (348913+786432*t)) 9 (40240253+90699264*t) 7 2059 "OOOOOOOEE" := by
  have base : Path 9420671 9 40240253 7 2059 "OOOOOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (348913+786432*t)=9420671+21233664*t by unfold Y; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path1_3 (t : Nat) :
    Path (X (1570111+3538944*t)) 8 (40240253+90699264*t) 7 2123 "OOOOOOEO" := by
  have base : Path 4710335 8 40240253 7 2123 "OOOOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (1570111+3538944*t)=4710335+10616832*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path1_4 (t : Nat) :
    Path (Y (1570111+3538944*t)) 10 (3353354+7558272*t) 4 119 "OEOOEOEEEE" := by
  have base : Path 42393017 10 3353354 4 119 "OEOOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (1570111+3538944*t)=42393017+95551488*t by unfold Y; omega]
  exact liftAffine (z:=93312) base (by decide) (by decide) t

theorem path1_5 (t : Nat) :
    Path (X (7065501+15925248*t)) 9 (3353354+7558272*t) 4 343 "OEOOEEEEO" := by
  have base : Path 21196505 9 3353354 4 343 "OEOOEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (7065501+15925248*t)=21196505+47775744*t by unfold X; omega]
  exact liftAffine (z:=93312) base (by decide) (by decide) t

theorem path1_6 (t : Nat) :
    Path (Y (7065501+15925248*t)) 16 (707348+1594323*t) 5 1607 "OOEEEEOOEOEEEEEE" := by
  have base : Path 190768547 16 707348 5 1607 "OOEEEEOOEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (7065501+15925248*t)=190768547+429981696*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem path1_7 (t : Nat) :
    Path (X (33495649+75497472*t)) 23 (707348+1594323*t) 10 11240083 "OEEEOOOEEEOOEEEOEEOEOEO" := by
  have base : Path 100486949 23 707348 10 11240083 "OEEEOOOEEEOOEEEOEEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (33495649+75497472*t)=100486949+226492416*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem path1_8 (t : Nat) :
    Path (Y (33495649+75497472*t)) 23 (2122040+4782969*t) 9 126451 "OOOOEEOEEEOEOOOEEEEEEEE" := by
  have base : Path 904382543 23 2122040 9 126451 "OOOOEEOEEEOEOOOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (33495649+75497472*t)=904382543+2038431744*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem path1_9 (t : Nat) :
    Path (X (2093473+4718592*t)) 19 (2122040+4782969*t) 11 2368633 "OEEEOOEOEOOOOEOEOEO" := by
  have base : Path 6280421 19 2122040 11 2368633 "OEEEOOEOEOOOOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (2093473+4718592*t)=6280421+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem path1_10 (t : Nat) :
    Path (Y (2093473+4718592*t)) 17 (943127+2125764*t) 7 11227 "OOOOEEEEOEOEOEEEE" := by
  have base : Path 56523791 17 943127 7 11227 "OOOOEEEEOEOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (2093473+4718592*t)=56523791+127401984*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem path1_11 (t : Nat) :
    Path (X (2791291+6291456*t)) 19 (943127+2125764*t) 10 1223701 "OOEEOEOEOOEOEEEOEOO" := by
  have base : Path 8373875 19 943127 10 1223701 "OOEEOEOEOOEOEEEOEOO" := by
    unfold Path; decide +kernel
  rw [show X (2791291+6291456*t)=8373875+18874368*t by unfold X; omega]
  exact liftAffine (z:=36) base (by decide) (by decide) t

theorem path1_12 (t : Nat) :
    Path (Y (2791291+6291456*t)) 21 (26198+59049*t) 6 192763 "OEEOEEEOEEEEEOOEOEEEE" := by
  have base : Path 75364877 21 26198 6 192763 "OEEOEEEOEEEEEOOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (2791291+6291456*t)=75364877+169869312*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path1_13 (t : Nat) :
    Path (X (147193+331776*t)) 12 (26198+59049*t) 5 2825 "OEEOEOOEEEEO" := by
  have base : Path 441581 12 26198 5 2825 "OEEOEOOEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (147193+331776*t)=441581+995328*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem path1_14 (t : Nat) :
    Path (Y (147193+331776*t)) 11 (157184+354294*t) 4 121 "OOOEEEOEEEE" := by
  have base : Path 3974231 11 157184 4 121 "OOOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (147193+331776*t)=3974231+8957952*t by unfold Y; omega]
  exact liftAffine (z:=4374) base (by decide) (by decide) t

theorem path1_15 (t : Nat) :
    Path (Y (2725+6144*t)) 10 (157184+354294*t) 7 4151 "OOEOOEOEOO" := by
  have base : Path 73595 10 157184 7 4151 "OOEOOEOEOO" := by
    unfold Path; decide +kernel
  rw [show Y (2725+6144*t)=73595+165888*t by unfold Y; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem branch1 (t : Nat) (ih : IH (2725+6144*t)) : Transfer (2725+6144*t) := by
  intro hx
  have x0 := (P53Three.meeting (path1_0 t) (path1_1 t)).mp hx
  have y0 : Converges (Y (348913+786432*t)) := by
    have e : AutoRank.Edge rows (348913+786432*t) (2725+6144*t) :=
      ⟨⟨2725,6144,348913,786432⟩,List.mem_of_getElem? (i:=352) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 348913 786432 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e x0
  have x1 := (P53Three.meeting (path1_2 t) (path1_3 t)).mp y0
  have y1 : Converges (Y (1570111+3538944*t)) := by
    have e : AutoRank.Edge rows (1570111+3538944*t) (2725+6144*t) :=
      ⟨⟨2725,6144,1570111,3538944⟩,List.mem_of_getElem? (i:=353) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 1570111 3538944 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e x1
  have x2 := (P53Three.meeting (path1_4 t) (path1_5 t)).mp y1
  have y2 : Converges (Y (7065501+15925248*t)) := by
    have e : AutoRank.Edge rows (7065501+15925248*t) (2725+6144*t) :=
      ⟨⟨2725,6144,7065501,15925248⟩,List.mem_of_getElem? (i:=354) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 7065501 15925248 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e x2
  have x3 := (P53Three.meeting (path1_6 t) (path1_7 t)).mp y2
  have y3 : Converges (Y (33495649+75497472*t)) := by
    have e : AutoRank.Edge rows (33495649+75497472*t) (2725+6144*t) :=
      ⟨⟨2725,6144,33495649,75497472⟩,List.mem_of_getElem? (i:=355) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 33495649 75497472 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e x3
  have x4 := (P53Three.meeting (path1_8 t) (path1_9 t)).mp y3
  have y4 : Converges (Y (2093473+4718592*t)) := by
    have e : AutoRank.Edge rows (2093473+4718592*t) (2725+6144*t) :=
      ⟨⟨2725,6144,2093473,4718592⟩,List.mem_of_getElem? (i:=356) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 2093473 4718592 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e x4
  have x5 := (P53Three.meeting (path1_10 t) (path1_11 t)).mp y4
  have y5 : Converges (Y (2791291+6291456*t)) := by
    have e : AutoRank.Edge rows (2791291+6291456*t) (2725+6144*t) :=
      ⟨⟨2725,6144,2791291,6291456⟩,List.mem_of_getElem? (i:=357) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 2791291 6291456 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e x5
  have x6 := (P53Three.meeting (path1_12 t) (path1_13 t)).mp y5
  have y6 : Converges (Y (147193+331776*t)) := by
    have e : AutoRank.Edge rows (147193+331776*t) (2725+6144*t) :=
      ⟨⟨2725,6144,147193,331776⟩,List.mem_of_getElem? (i:=358) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 147193 331776 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e x6
  exact (P53Three.meeting (path1_14 t) (path1_15 t)).mp y6

theorem path2_0 (t : Nat) :
    Path (X (4773+6144*t)) 3 (16112+20736*t) 2 7 "OEO" := by
  have base : Path 14321 3 16112 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (4773+6144*t)=14321+18432*t by unfold X; omega]
  exact liftAffine (z:=2304) base (by decide) (by decide) t

theorem path2_1 (t : Nat) :
    Path (X (9547+12288*t)) 4 (16112+20736*t) 2 5 "OOEE" := by
  have base : Path 28643 4 16112 2 5 "OOEE" := by
    unfold Path; decide +kernel
  rw [show X (9547+12288*t)=28643+36864*t by unfold X; omega]
  exact liftAffine (z:=2304) base (by decide) (by decide) t

theorem path2_2 (t : Nat) :
    Path (Y (9547+12288*t)) 0 (257789+331776*t) 0 0 "" := by
  have base : Path 257789 0 257789 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (9547+12288*t)=257789+331776*t by unfold Y; omega]
  exact liftAffine (z:=331776) base (by decide) (by decide) t

theorem path2_3 (t : Nat) :
    Path (X (76381+98304*t)) 3 (257789+331776*t) 2 7 "OEO" := by
  have base : Path 229145 3 257789 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (76381+98304*t)=229145+294912*t by unfold X; omega]
  exact liftAffine (z:=36864) base (by decide) (by decide) t

theorem path2_4 (t : Nat) :
    Path (Y (76381+98304*t)) 13 (61175+78732*t) 5 4999 "OOEEEEEEOOOEE" := by
  have base : Path 2062307 13 61175 5 4999 "OOEEEEEEOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (76381+98304*t)=2062307+2654208*t by unfold Y; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem path2_5 (t : Nat) :
    Path (X (229141+294912*t)) 13 (61175+78732*t) 6 12775 "OEOEOEEEEOOEO" := by
  have base : Path 687425 13 61175 6 12775 "OEOEOEEEEOOEO" := by
    unfold Path; decide +kernel
  rw [show X (229141+294912*t)=687425+884736*t by unfold X; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

theorem path2_6 (t : Nat) :
    Path (Y (229141+294912*t)) 11 (244694+314928*t) 4 325 "OOEOEEEEOEE" := by
  have base : Path 6186827 11 244694 4 325 "OOEOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (229141+294912*t)=6186827+7962624*t by unfold Y; omega]
  exact liftAffine (z:=3888) base (by decide) (by decide) t

theorem path2_7 (t : Nat) :
    Path (Y (4773+6144*t)) 7 (244694+314928*t) 5 319 "OOEOOEO" := by
  have base : Path 128891 7 244694 5 319 "OOEOOEO" := by
    unfold Path; decide +kernel
  rw [show Y (4773+6144*t)=128891+165888*t by unfold Y; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem branch2 (t : Nat) (ih : IH (4773+6144*t)) : Transfer (4773+6144*t) := by
  intro hx
  have x0 := (P53Three.meeting (path2_0 t) (path2_1 t)).mp hx
  have y0 : Converges (Y (9547+12288*t)) := by
    have e : AutoRank.Edge rows (9547+12288*t) (4773+6144*t) :=
      ⟨⟨4773,6144,9547,12288⟩,List.mem_of_getElem? (i:=359) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 9547 12288 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e x0
  have x1 := (P53Three.meeting (path2_2 t) (path2_3 t)).mp y0
  have y1 : Converges (Y (76381+98304*t)) := by
    have e : AutoRank.Edge rows (76381+98304*t) (4773+6144*t) :=
      ⟨⟨4773,6144,76381,98304⟩,List.mem_of_getElem? (i:=360) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 76381 98304 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e x1
  have x2 := (P53Three.meeting (path2_4 t) (path2_5 t)).mp y1
  have y2 : Converges (Y (229141+294912*t)) := by
    have e : AutoRank.Edge rows (229141+294912*t) (4773+6144*t) :=
      ⟨⟨4773,6144,229141,294912⟩,List.mem_of_getElem? (i:=361) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 229141 294912 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e x2
  exact (P53Three.meeting (path2_6 t) (path2_7 t)).mp y2

theorem active677 (i : Nat) (ph : i%2048=677) (need : P53Weighted.Need i) (ih : IH i) :
    Transfer i := by
  have h := P53Local322.needTernary need
  have eq : i = 2048*(i/2048)+677 := by omega
  by_cases z : (i/2048)%3=1
  · have f : i=2725+6144*(i/2048/3) := by omega
    rw [f] at ih ⊢
    exact branch1 _ ih
  · have o : (i/2048)%3=2 := by omega
    have f : i=4773+6144*(i/2048/3) := by omega
    rw [f] at ih ⊢
    exact branch2 _ ih

end P53Repair677
