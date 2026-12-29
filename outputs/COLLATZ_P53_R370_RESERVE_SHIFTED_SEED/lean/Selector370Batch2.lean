import Selector370Core
open Pruned370
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Selector370Batch2
def bank100 : List Prog := []
def route100 : Route := ⟨⟨27456,131072⟩,17,17,[]⟩
theorem ok100 : RouteOK bank100 route100 = true := by decide
def bank101 : List Prog := [⟨224,256⟩,⟨252,288⟩]
def route101 : Route := ⟨⟨85561,131072⟩,8,17,[⟨⟨⟨15228,23328⟩,17,5,0,⟨1233470,1889568⟩,0⟩,⟨252,288⟩,52,81⟩,⟨⟨⟨13536,20736⟩,5,8,0,⟨1096418,1679616⟩,0⟩,⟨224,256⟩,52,81⟩]⟩
theorem ok101 : RouteOK bank101 route101 = true := by decide
def bank102 : List Prog := []
def route102 : Route := ⟨⟨92992,131072⟩,17,17,[]⟩
theorem ok102 : RouteOK bank102 route102 = true := by decide
def bank103 : List Prog := [⟨1152,4096⟩]
def route103 : Route := ⟨⟨17920,147456⟩,12,14,[⟨⟨⟨13440,110592⟩,14,12,0,⟨1088642,8957952⟩,0⟩,⟨1152,4096⟩,3,27⟩]⟩
theorem ok103 : RouteOK bank103 route103 = true := by decide
def bank104 : List Prog := [⟨224,256⟩]
def route104 : Route := ⟨⟨26624,147456⟩,8,14,[⟨⟨⟨11232,62208⟩,14,8,0,⟨909794,5038848⟩,0⟩,⟨224,256⟩,43,243⟩]⟩
theorem ok104 : RouteOK bank104 route104 = true := by decide
def bank105 : List Prog := [⟨896,1024⟩]
def route105 : Route := ⟨⟨63488,147456⟩,10,14,[⟨⟨⟨35712,82944⟩,14,10,0,⟨2892674,6718464⟩,0⟩,⟨896,1024⟩,34,81⟩]⟩
theorem ok105 : RouteOK bank105 route105 = true := by decide
def bank106 : List Prog := [⟨224,256⟩]
def route106 : Route := ⟨⟨92160,147456⟩,8,14,[⟨⟨⟨38880,62208⟩,14,8,0,⟨3149282,5038848⟩,0⟩,⟨224,256⟩,151,243⟩]⟩
theorem ok106 : RouteOK bank106 route106 = true := by decide
def bank107 : List Prog := [⟨896,1024⟩]
def route107 : Route := ⟨⟨96256,147456⟩,10,14,[⟨⟨⟨54144,82944⟩,14,10,0,⟨4385666,6718464⟩,0⟩,⟨896,1024⟩,52,81⟩]⟩
theorem ok107 : RouteOK bank107 route107 = true := by decide
def bank108 : List Prog := [⟨224,256⟩]
def route108 : Route := ⟨⟨124928,147456⟩,8,14,[⟨⟨⟨52704,62208⟩,14,8,0,⟨4269026,5038848⟩,0⟩,⟨224,256⟩,205,243⟩]⟩
theorem ok108 : RouteOK bank108 route108 = true := by decide
def bank109 : List Prog := [⟨896,1024⟩]
def route109 : Route := ⟨⟨129024,147456⟩,10,14,[⟨⟨⟨72576,82944⟩,14,10,0,⟨5878658,6718464⟩,0⟩,⟨896,1024⟩,70,81⟩]⟩
theorem ok109 : RouteOK bank109 route109 = true := by decide
def bank110 : List Prog := [⟨896,1024⟩]
def route110 : Route := ⟨⟨145408,147456⟩,10,14,[⟨⟨⟨81792,82944⟩,14,10,0,⟨6625154,6718464⟩,0⟩,⟨896,1024⟩,79,81⟩]⟩
theorem ok110 : RouteOK bank110 route110 = true := by decide
def bank111 : List Prog := [⟨8,128⟩]
def route111 : Route := ⟨⟨3200,165888⟩,7,11,[⟨⟨⟨1800,93312⟩,11,7,0,⟨145802,7558272⟩,0⟩,⟨8,128⟩,14,729⟩]⟩
theorem ok111 : RouteOK bank111 route111 = true := by decide
def bank112 : List Prog := [⟨96,512⟩]
def route112 : Route := ⟨⟨12416,165888⟩,9,11,[⟨⟨⟨9312,124416⟩,11,9,0,⟨754274,10077696⟩,0⟩,⟨96,512⟩,18,243⟩]⟩
theorem ok112 : RouteOK bank112 route112 = true := by decide
def bank113 : List Prog := [⟨8,128⟩]
def route113 : Route := ⟨⟨17536,165888⟩,7,11,[⟨⟨⟨9864,93312⟩,11,7,0,⟨798986,7558272⟩,0⟩,⟨8,128⟩,77,729⟩]⟩
theorem ok113 : RouteOK bank113 route113 = true := by decide
def bank114 : List Prog := [⟨96,512⟩]
def route114 : Route := ⟨⟨18560,165888⟩,9,11,[⟨⟨⟨13920,124416⟩,11,9,0,⟨1127522,10077696⟩,0⟩,⟨96,512⟩,27,243⟩]⟩
theorem ok114 : RouteOK bank114 route114 = true := by decide
def bank115 : List Prog := [⟨32,512⟩]
def route115 : Route := ⟨⟨38272,165888⟩,9,11,[⟨⟨⟨28704,124416⟩,11,9,0,⟨2325026,10077696⟩,0⟩,⟨32,512⟩,56,243⟩]⟩
theorem ok115 : RouteOK bank115 route115 = true := by decide
def bank116 : List Prog := [⟨96,512⟩]
def route116 : Route := ⟨⟨39040,165888⟩,9,11,[⟨⟨⟨29280,124416⟩,11,9,0,⟨2371682,10077696⟩,0⟩,⟨96,512⟩,57,243⟩]⟩
theorem ok116 : RouteOK bank116 route116 = true := by decide
def bank117 : List Prog := [⟨8,128⟩]
def route117 : Route := ⟨⟨48256,165888⟩,7,11,[⟨⟨⟨27144,93312⟩,11,7,0,⟨2198666,7558272⟩,0⟩,⟨8,128⟩,212,729⟩]⟩
theorem ok117 : RouteOK bank117 route117 = true := by decide
def bank118 : List Prog := [⟨166,512⟩]
def route118 : Route := ⟨⟨66440,165888⟩,9,11,[⟨⟨⟨49830,124416⟩,11,9,0,⟨4036232,10077696⟩,0⟩,⟨166,512⟩,97,243⟩]⟩
theorem ok118 : RouteOK bank118 route118 = true := by decide
def bank119 : List Prog := [⟨96,512⟩]
def route119 : Route := ⟨⟨67712,165888⟩,9,11,[⟨⟨⟨50784,124416⟩,11,9,0,⟨4113506,10077696⟩,0⟩,⟨96,512⟩,99,243⟩]⟩
theorem ok119 : RouteOK bank119 route119 = true := by decide
def bank120 : List Prog := [⟨32,512⟩]
def route120 : Route := ⟨⟨91520,165888⟩,9,11,[⟨⟨⟨68640,124416⟩,11,9,0,⟨5559842,10077696⟩,0⟩,⟨32,512⟩,134,243⟩]⟩
theorem ok120 : RouteOK bank120 route120 = true := by decide
def bank121 : List Prog := [⟨96,512⟩]
def route121 : Route := ⟨⟨94336,165888⟩,9,11,[⟨⟨⟨70752,124416⟩,11,9,0,⟨5730914,10077696⟩,0⟩,⟨96,512⟩,138,243⟩]⟩
theorem ok121 : RouteOK bank121 route121 = true := by decide
def bank122 : List Prog := [⟨96,512⟩]
def route122 : Route := ⟨⟨100480,165888⟩,9,11,[⟨⟨⟨75360,124416⟩,11,9,0,⟨6104162,10077696⟩,0⟩,⟨96,512⟩,147,243⟩]⟩
theorem ok122 : RouteOK bank122 route122 = true := by decide
def bank123 : List Prog := [⟨8,128⟩]
def route123 : Route := ⟨⟨101504,165888⟩,7,11,[⟨⟨⟨57096,93312⟩,11,7,0,⟨4624778,7558272⟩,0⟩,⟨8,128⟩,446,729⟩]⟩
theorem ok123 : RouteOK bank123 route123 = true := by decide
def bank124 : List Prog := [⟨8,128⟩]
def route124 : Route := ⟨⟨121984,165888⟩,7,11,[⟨⟨⟨68616,93312⟩,11,7,0,⟨5557898,7558272⟩,0⟩,⟨8,128⟩,536,729⟩]⟩
theorem ok124 : RouteOK bank124 route124 = true := by decide
def bank125 : List Prog := [⟨8,128⟩]
def route125 : Route := ⟨⟨126080,165888⟩,7,11,[⟨⟨⟨70920,93312⟩,11,7,0,⟨5744522,7558272⟩,0⟩,⟨8,128⟩,554,729⟩]⟩
theorem ok125 : RouteOK bank125 route125 = true := by decide
def bank126 : List Prog := [⟨96,512⟩]
def route126 : Route := ⟨⟨131200,165888⟩,9,11,[⟨⟨⟨98400,124416⟩,11,9,0,⟨7970402,10077696⟩,0⟩,⟨96,512⟩,192,243⟩]⟩
theorem ok126 : RouteOK bank126 route126 = true := by decide
def bank127 : List Prog := [⟨32,512⟩]
def route127 : Route := ⟨⟨142720,165888⟩,9,11,[⟨⟨⟨107040,124416⟩,11,9,0,⟨8670242,10077696⟩,0⟩,⟨32,512⟩,209,243⟩]⟩
theorem ok127 : RouteOK bank127 route127 = true := by decide
def bank128 : List Prog := [⟨8,128⟩]
def route128 : Route := ⟨⟨156800,165888⟩,7,11,[⟨⟨⟨88200,93312⟩,11,7,0,⟨7144202,7558272⟩,0⟩,⟨8,128⟩,689,729⟩]⟩
theorem ok128 : RouteOK bank128 route128 = true := by decide
def bank129 : List Prog := [⟨96,512⟩]
def route129 : Route := ⟨⟨54784,221184⟩,9,13,[⟨⟨⟨30816,124416⟩,13,9,0,⟨2496098,10077696⟩,0⟩,⟨96,512⟩,60,243⟩]⟩
theorem ok129 : RouteOK bank129 route129 = true := by decide
def bank130 : List Prog := [⟨384,2048⟩]
def route130 : Route := ⟨⟨123392,221184⟩,11,13,[⟨⟨⟨92544,165888⟩,13,11,0,⟨7496066,13436928⟩,0⟩,⟨384,2048⟩,45,81⟩]⟩
theorem ok130 : RouteOK bank130 route130 = true := by decide
def bank131 : List Prog := [⟨8,128⟩]
def route131 : Route := ⟨⟨165376,221184⟩,7,13,[⟨⟨⟨69768,93312⟩,13,7,0,⟨5651210,7558272⟩,0⟩,⟨8,128⟩,545,729⟩]⟩
theorem ok131 : RouteOK bank131 route131 = true := by decide
def bank132 : List Prog := [⟨224,256⟩]
def route132 : Route := ⟨⟨163456,248832⟩,8,10,[⟨⟨⟨122592,186624⟩,10,8,0,⟨9929954,15116544⟩,0⟩,⟨224,256⟩,478,729⟩]⟩
theorem ok132 : RouteOK bank132 route132 = true := by decide
def bank133 : List Prog := [⟨224,256⟩]
def route133 : Route := ⟨⟨182912,248832⟩,8,10,[⟨⟨⟨137184,186624⟩,10,8,0,⟨11111906,15116544⟩,0⟩,⟨224,256⟩,535,729⟩]⟩
theorem ok133 : RouteOK bank133 route133 = true := by decide
def bank134 : List Prog := [⟨224,256⟩]
def route134 : Route := ⟨⟨200320,248832⟩,8,10,[⟨⟨⟨150240,186624⟩,10,8,0,⟨12169442,15116544⟩,0⟩,⟨224,256⟩,586,729⟩]⟩
theorem ok134 : RouteOK bank134 route134 = true := by decide
def bank135 : List Prog := [⟨8,128⟩,⟨12,192⟩]
def route135 : Route := ⟨⟨151097,262144⟩,7,18,[⟨⟨⟨26892,46656⟩,18,6,0,⟨2178254,3779136⟩,0⟩,⟨12,192⟩,140,243⟩,⟨⟨⟨17928,31104⟩,6,7,0,⟨1452170,2519424⟩,0⟩,⟨8,128⟩,140,243⟩]⟩
theorem ok135 : RouteOK bank135 route135 = true := by decide
def bank136 : List Prog := [⟨252,288⟩,⟨896,1024⟩]
def route136 : Route := ⟨⟨200249,262144⟩,5,18,[⟨⟨⟨63360,82944⟩,18,10,0,⟨5132162,6718464⟩,0⟩,⟨896,1024⟩,61,81⟩,⟨⟨⟨17820,23328⟩,10,5,0,⟨1443422,1889568⟩,0⟩,⟨252,288⟩,61,81⟩]⟩
theorem ok136 : RouteOK bank136 route136 = true := by decide
def bank137 : List Prog := [⟨8,128⟩]
def route137 : Route := ⟨⟨2048,294912⟩,7,15,[⟨⟨⟨648,93312⟩,15,7,0,⟨52490,7558272⟩,0⟩,⟨8,128⟩,5,729⟩]⟩
theorem ok137 : RouteOK bank137 route137 = true := by decide
def bank138 : List Prog := [⟨96,512⟩]
def route138 : Route := ⟨⟨18432,294912⟩,9,15,[⟨⟨⟨7776,124416⟩,15,9,0,⟨629858,10077696⟩,0⟩,⟨96,512⟩,15,243⟩]⟩
theorem ok138 : RouteOK bank138 route138 = true := by decide
def bank139 : List Prog := [⟨384,2048⟩]
def route139 : Route := ⟨⟨22528,294912⟩,11,15,[⟨⟨⟨12672,165888⟩,15,11,0,⟨1026434,13436928⟩,0⟩,⟨384,2048⟩,6,81⟩]⟩
theorem ok139 : RouteOK bank139 route139 = true := by decide
def bank140 : List Prog := [⟨96,512⟩]
def route140 : Route := ⟨⟨51200,294912⟩,9,15,[⟨⟨⟨21600,124416⟩,15,9,0,⟨1749602,10077696⟩,0⟩,⟨96,512⟩,42,243⟩]⟩
theorem ok140 : RouteOK bank140 route140 = true := by decide
def bank141 : List Prog := [⟨384,2048⟩]
def route141 : Route := ⟨⟨55296,294912⟩,11,15,[⟨⟨⟨31104,165888⟩,15,11,0,⟨2519426,13436928⟩,0⟩,⟨384,2048⟩,15,81⟩]⟩
theorem ok141 : RouteOK bank141 route141 = true := by decide
def bank142 : List Prog := [⟨8,128⟩]
def route142 : Route := ⟨⟨100352,294912⟩,7,15,[⟨⟨⟨31752,93312⟩,15,7,0,⟨2571914,7558272⟩,0⟩,⟨8,128⟩,248,729⟩]⟩
theorem ok142 : RouteOK bank142 route142 = true := by decide
def bank143 : List Prog := [⟨384,2048⟩]
def route143 : Route := ⟨⟨120832,294912⟩,11,15,[⟨⟨⟨67968,165888⟩,15,11,0,⟨5505410,13436928⟩,0⟩,⟨384,2048⟩,33,81⟩]⟩
theorem ok143 : RouteOK bank143 route143 = true := by decide
def bank144 : List Prog := [⟨1952,2048⟩]
def route144 : Route := ⟨⟨141824,294912⟩,11,15,[⟨⟨⟨79776,165888⟩,15,11,0,⟨6461858,13436928⟩,0⟩,⟨1952,2048⟩,38,81⟩]⟩
theorem ok144 : RouteOK bank144 route144 = true := by decide
def bank145 : List Prog := [⟨96,512⟩]
def route145 : Route := ⟨⟨149504,294912⟩,9,15,[⟨⟨⟨63072,124416⟩,15,9,0,⟨5108834,10077696⟩,0⟩,⟨96,512⟩,123,243⟩]⟩
theorem ok145 : RouteOK bank145 route145 = true := by decide
def bank146 : List Prog := [⟨8,128⟩]
def route146 : Route := ⟨⟨165888,294912⟩,7,15,[⟨⟨⟨52488,93312⟩,15,7,0,⟨4251530,7558272⟩,0⟩,⟨8,128⟩,410,729⟩]⟩
theorem ok146 : RouteOK bank146 route146 = true := by decide
def bank147 : List Prog := [⟨32,512⟩]
def route147 : Route := ⟨⟨169984,294912⟩,9,15,[⟨⟨⟨71712,124416⟩,15,9,0,⟨5808674,10077696⟩,0⟩,⟨32,512⟩,140,243⟩]⟩
theorem ok147 : RouteOK bank147 route147 = true := by decide
def bank148 : List Prog := [⟨8,128⟩]
def route148 : Route := ⟨⟨198656,294912⟩,7,15,[⟨⟨⟨62856,93312⟩,15,7,0,⟨5091338,7558272⟩,0⟩,⟨8,128⟩,491,729⟩]⟩
theorem ok148 : RouteOK bank148 route148 = true := by decide
def bank149 : List Prog := [⟨32,512⟩]
def route149 : Route := ⟨⟨202752,294912⟩,9,15,[⟨⟨⟨85536,124416⟩,15,9,0,⟨6928418,10077696⟩,0⟩,⟨32,512⟩,167,243⟩]⟩
theorem ok149 : RouteOK bank149 route149 = true := by decide
end Selector370Batch2
