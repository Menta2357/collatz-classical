import Selector370Core
open Pruned370
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Selector370Batch0
def bank0 : List Prog := [⟨224,256⟩]
def route0 : Route := ⟨⟨640,1024⟩,8,10,[⟨⟨⟨480,768⟩,10,8,0,⟨38882,62208⟩,0⟩,⟨224,256⟩,1,3⟩]⟩
theorem ok0 : RouteOK bank0 route0 = true := by decide
def bank1 : List Prog := [⟨96,512⟩]
def route1 : Route := ⟨⟨128,2048⟩,9,11,[⟨⟨⟨96,1536⟩,11,9,0,⟨7778,124416⟩,0⟩,⟨96,512⟩,0,3⟩]⟩
theorem ok1 : RouteOK bank1 route1 = true := by decide
def bank2 : List Prog := [⟨160,512⟩]
def route2 : Route := ⟨⟨896,2048⟩,9,11,[⟨⟨⟨672,1536⟩,11,9,0,⟨54434,124416⟩,0⟩,⟨160,512⟩,1,3⟩]⟩
theorem ok2 : RouteOK bank2 route2 = true := by decide
def bank3 : List Prog := [⟨32,512⟩]
def route3 : Route := ⟨⟨1408,2048⟩,9,11,[⟨⟨⟨1056,1536⟩,11,9,0,⟨85538,124416⟩,0⟩,⟨32,512⟩,2,3⟩]⟩
theorem ok3 : RouteOK bank3 route3 = true := by decide
def bank4 : List Prog := [⟨224,512⟩]
def route4 : Route := ⟨⟨1664,2048⟩,9,11,[⟨⟨⟨1248,1536⟩,11,9,0,⟨101090,124416⟩,0⟩,⟨224,512⟩,2,3⟩]⟩
theorem ok4 : RouteOK bank4 route4 = true := by decide
def bank5 : List Prog := [⟨288,1024⟩]
def route5 : Route := ⟨⟨384,4096⟩,10,12,[⟨⟨⟨288,3072⟩,12,10,0,⟨23330,248832⟩,0⟩,⟨288,1024⟩,0,3⟩]⟩
theorem ok5 : RouteOK bank5 route5 = true := by decide
def bank6 : List Prog := [⟨896,1024⟩]
def route6 : Route := ⟨⟨2560,4096⟩,10,12,[⟨⟨⟨1920,3072⟩,12,10,0,⟨155522,248832⟩,0⟩,⟨896,1024⟩,1,3⟩]⟩
theorem ok6 : RouteOK bank6 route6 = true := by decide
def bank7 : List Prog := [⟨544,1024⟩]
def route7 : Route := ⟨⟨3456,4096⟩,10,12,[⟨⟨⟨2592,3072⟩,12,10,0,⟨209954,248832⟩,0⟩,⟨544,1024⟩,2,3⟩]⟩
theorem ok7 : RouteOK bank7 route7 = true := by decide
def bank8 : List Prog := [⟨616,1024⟩]
def route8 : Route := ⟨⟨3552,4096⟩,10,12,[⟨⟨⟨2664,3072⟩,12,10,0,⟨215786,248832⟩,0⟩,⟨616,1024⟩,2,3⟩]⟩
theorem ok8 : RouteOK bank8 route8 = true := by decide
def bank9 : List Prog := [⟨224,256⟩]
def route9 : Route := ⟨⟨3584,4096⟩,8,12,[⟨⟨⟨2016,2304⟩,12,8,0,⟨163298,186624⟩,0⟩,⟨224,256⟩,7,9⟩]⟩
theorem ok9 : RouteOK bank9 route9 = true := by decide
def bank10 : List Prog := [⟨8,128⟩]
def route10 : Route := ⟨⟨3424,4608⟩,7,9,[⟨⟨⟨2568,3456⟩,9,7,0,⟨208010,279936⟩,0⟩,⟨8,128⟩,20,27⟩]⟩
theorem ok10 : RouteOK bank10 route10 = true := by decide
def bank11 : List Prog := [⟨384,2048⟩]
def route11 : Route := ⟨⟨512,8192⟩,11,13,[⟨⟨⟨384,6144⟩,13,11,0,⟨31106,497664⟩,0⟩,⟨384,2048⟩,0,3⟩]⟩
theorem ok11 : RouteOK bank11 route11 = true := by decide
def bank12 : List Prog := []
def route12 : Route := ⟨⟨816,8192⟩,13,13,[]⟩
theorem ok12 : RouteOK bank12 route12 = true := by decide
def bank13 : List Prog := [⟨8,128⟩]
def route13 : Route := ⟨⟨1536,8192⟩,7,13,[⟨⟨⟨648,3456⟩,13,7,0,⟨52490,279936⟩,0⟩,⟨8,128⟩,5,27⟩]⟩
theorem ok13 : RouteOK bank13 route13 = true := by decide
def bank14 : List Prog := [⟨334,2048⟩]
def route14 : Route := ⟨⟨3176,8192⟩,11,13,[⟨⟨⟨2382,6144⟩,13,11,0,⟨192944,497664⟩,0⟩,⟨334,2048⟩,1,3⟩]⟩
theorem ok14 : RouteOK bank14 route14 = true := by decide
def bank15 : List Prog := [⟨32,512⟩]
def route15 : Route := ⟨⟨4608,8192⟩,9,13,[⟨⟨⟨2592,4608⟩,13,9,0,⟨209954,373248⟩,0⟩,⟨32,512⟩,5,9⟩]⟩
theorem ok15 : RouteOK bank15 route15 = true := by decide
def bank16 : List Prog := [⟨32,2048⟩]
def route16 : Route := ⟨⟨5504,8192⟩,11,13,[⟨⟨⟨4128,6144⟩,13,11,0,⟨334370,497664⟩,0⟩,⟨32,2048⟩,2,3⟩]⟩
theorem ok16 : RouteOK bank16 route16 = true := by decide
def bank17 : List Prog := [⟨96,512⟩]
def route17 : Route := ⟨⟨5632,8192⟩,9,13,[⟨⟨⟨3168,4608⟩,13,9,0,⟨256610,373248⟩,0⟩,⟨96,512⟩,6,9⟩]⟩
theorem ok17 : RouteOK bank17 route17 = true := by decide
def bank18 : List Prog := [⟨160,512⟩]
def route18 : Route := ⟨⟨6656,8192⟩,9,13,[⟨⟨⟨3744,4608⟩,13,9,0,⟨303266,373248⟩,0⟩,⟨160,512⟩,7,9⟩]⟩
theorem ok18 : RouteOK bank18 route18 = true := by decide
def bank19 : List Prog := [⟨1952,2048⟩]
def route19 : Route := ⟨⟨8064,8192⟩,11,13,[⟨⟨⟨6048,6144⟩,13,11,0,⟨489890,497664⟩,0⟩,⟨1952,2048⟩,2,3⟩]⟩
theorem ok19 : RouteOK bank19 route19 = true := by decide
def bank20 : List Prog := [⟨224,256⟩]
def route20 : Route := ⟨⟨1664,9216⟩,8,10,[⟨⟨⟨1248,6912⟩,10,8,0,⟨101090,559872⟩,0⟩,⟨224,256⟩,4,27⟩]⟩
theorem ok20 : RouteOK bank20 route20 = true := by decide
def bank21 : List Prog := [⟨224,256⟩]
def route21 : Route := ⟨⟨3712,9216⟩,8,10,[⟨⟨⟨2784,6912⟩,10,8,0,⟨225506,559872⟩,0⟩,⟨224,256⟩,10,27⟩]⟩
theorem ok21 : RouteOK bank21 route21 = true := by decide
def bank22 : List Prog := [⟨224,256⟩]
def route22 : Route := ⟨⟨4736,9216⟩,8,10,[⟨⟨⟨3552,6912⟩,10,8,0,⟨287714,559872⟩,0⟩,⟨224,256⟩,13,27⟩]⟩
theorem ok22 : RouteOK bank22 route22 = true := by decide
def bank23 : List Prog := [⟨224,256⟩]
def route23 : Route := ⟨⟨6784,9216⟩,8,10,[⟨⟨⟨5088,6912⟩,10,8,0,⟨412130,559872⟩,0⟩,⟨224,256⟩,19,27⟩]⟩
theorem ok23 : RouteOK bank23 route23 = true := by decide
def bank24 : List Prog := [⟨8,128⟩]
def route24 : Route := ⟨⟨3424,13824⟩,7,9,[⟨⟨⟨2568,10368⟩,9,7,0,⟨208010,839808⟩,0⟩,⟨8,128⟩,20,81⟩]⟩
theorem ok24 : RouteOK bank24 route24 = true := by decide
def bank25 : List Prog := [⟨8,128⟩]
def route25 : Route := ⟨⟨5984,13824⟩,7,9,[⟨⟨⟨4488,10368⟩,9,7,0,⟨363530,839808⟩,0⟩,⟨8,128⟩,35,81⟩]⟩
theorem ok25 : RouteOK bank25 route25 = true := by decide
def bank26 : List Prog := [⟨1152,4096⟩]
def route26 : Route := ⟨⟨1536,16384⟩,12,14,[⟨⟨⟨1152,12288⟩,14,12,0,⟨93314,995328⟩,0⟩,⟨1152,4096⟩,0,3⟩]⟩
theorem ok26 : RouteOK bank26 route26 = true := by decide
def bank27 : List Prog := []
def route27 : Route := ⟨⟨1692,16384⟩,14,14,[]⟩
theorem ok27 : RouteOK bank27 route27 = true := by decide
def bank28 : List Prog := [⟨544,1024⟩]
def route28 : Route := ⟨⟨4608,16384⟩,10,14,[⟨⟨⟨2592,9216⟩,14,10,0,⟨209954,746496⟩,0⟩,⟨544,1024⟩,2,9⟩]⟩
theorem ok28 : RouteOK bank28 route28 = true := by decide
def bank29 : List Prog := [⟨616,1024⟩]
def route29 : Route := ⟨⟨4736,16384⟩,10,14,[⟨⟨⟨2664,9216⟩,14,10,0,⟨215786,746496⟩,0⟩,⟨616,1024⟩,2,9⟩]⟩
theorem ok29 : RouteOK bank29 route29 = true := by decide
def bank30 : List Prog := []
def route30 : Route := ⟨⟨9884,16384⟩,14,14,[]⟩
theorem ok30 : RouteOK bank30 route30 = true := by decide
def bank31 : List Prog := [⟨224,256⟩]
def route31 : Route := ⟨⟨10240,16384⟩,8,14,[⟨⟨⟨4320,6912⟩,14,8,0,⟨349922,559872⟩,0⟩,⟨224,256⟩,16,27⟩]⟩
theorem ok31 : RouteOK bank31 route31 = true := by decide
def bank32 : List Prog := [⟨896,1024⟩]
def route32 : Route := ⟨⟨14336,16384⟩,10,14,[⟨⟨⟨8064,9216⟩,14,10,0,⟨653186,746496⟩,0⟩,⟨896,1024⟩,7,9⟩]⟩
theorem ok32 : RouteOK bank32 route32 = true := by decide
def bank33 : List Prog := [⟨96,512⟩]
def route33 : Route := ⟨⟨128,18432⟩,9,11,[⟨⟨⟨96,13824⟩,11,9,0,⟨7778,1119744⟩,0⟩,⟨96,512⟩,0,27⟩]⟩
theorem ok33 : RouteOK bank33 route33 = true := by decide
def bank34 : List Prog := [⟨32,512⟩]
def route34 : Route := ⟨⟨1408,18432⟩,9,11,[⟨⟨⟨1056,13824⟩,11,9,0,⟨85538,1119744⟩,0⟩,⟨32,512⟩,2,27⟩]⟩
theorem ok34 : RouteOK bank34 route34 = true := by decide
def bank35 : List Prog := [⟨160,512⟩]
def route35 : Route := ⟨⟨2944,18432⟩,9,11,[⟨⟨⟨2208,13824⟩,11,9,0,⟨178850,1119744⟩,0⟩,⟨160,512⟩,4,27⟩]⟩
theorem ok35 : RouteOK bank35 route35 = true := by decide
def bank36 : List Prog := [⟨96,512⟩]
def route36 : Route := ⟨⟨6272,18432⟩,9,11,[⟨⟨⟨4704,13824⟩,11,9,0,⟨381026,1119744⟩,0⟩,⟨96,512⟩,9,27⟩]⟩
theorem ok36 : RouteOK bank36 route36 = true := by decide
def bank37 : List Prog := [⟨96,512⟩]
def route37 : Route := ⟨⟨8320,18432⟩,9,11,[⟨⟨⟨6240,13824⟩,11,9,0,⟨505442,1119744⟩,0⟩,⟨96,512⟩,12,27⟩]⟩
theorem ok37 : RouteOK bank37 route37 = true := by decide
def bank38 : List Prog := [⟨96,512⟩]
def route38 : Route := ⟨⟨12416,18432⟩,9,11,[⟨⟨⟨9312,13824⟩,11,9,0,⟨754274,1119744⟩,0⟩,⟨96,512⟩,18,27⟩]⟩
theorem ok38 : RouteOK bank38 route38 = true := by decide
def bank39 : List Prog := [⟨32,512⟩]
def route39 : Route := ⟨⟨13696,18432⟩,9,11,[⟨⟨⟨10272,13824⟩,11,9,0,⟨832034,1119744⟩,0⟩,⟨32,512⟩,20,27⟩]⟩
theorem ok39 : RouteOK bank39 route39 = true := by decide
def bank40 : List Prog := [⟨8,128⟩]
def route40 : Route := ⟨⟨15488,18432⟩,7,11,[⟨⟨⟨8712,10368⟩,11,7,0,⟨705674,839808⟩,0⟩,⟨8,128⟩,68,81⟩]⟩
theorem ok40 : RouteOK bank40 route40 = true := by decide
def bank41 : List Prog := [⟨224,256⟩]
def route41 : Route := ⟨⟨1664,27648⟩,8,10,[⟨⟨⟨1248,20736⟩,10,8,0,⟨101090,1679616⟩,0⟩,⟨224,256⟩,4,81⟩]⟩
theorem ok41 : RouteOK bank41 route41 = true := by decide
def bank42 : List Prog := [⟨224,256⟩]
def route42 : Route := ⟨⟨6784,27648⟩,8,10,[⟨⟨⟨5088,20736⟩,10,8,0,⟨412130,1679616⟩,0⟩,⟨224,256⟩,19,81⟩]⟩
theorem ok42 : RouteOK bank42 route42 = true := by decide
def bank43 : List Prog := [⟨224,256⟩]
def route43 : Route := ⟨⟨17024,27648⟩,8,10,[⟨⟨⟨12768,20736⟩,10,8,0,⟨1034210,1679616⟩,0⟩,⟨224,256⟩,49,81⟩]⟩
theorem ok43 : RouteOK bank43 route43 = true := by decide
def bank44 : List Prog := []
def route44 : Route := ⟨⟨24156,31104⟩,7,7,[]⟩
theorem ok44 : RouteOK bank44 route44 = true := by decide
def bank45 : List Prog := [⟨8,128⟩]
def route45 : Route := ⟨⟨2048,32768⟩,7,15,[⟨⟨⟨648,10368⟩,15,7,0,⟨52490,839808⟩,0⟩,⟨8,128⟩,5,81⟩]⟩
theorem ok45 : RouteOK bank45 route45 = true := by decide
def bank46 : List Prog := [⟨32,512⟩]
def route46 : Route := ⟨⟨6144,32768⟩,9,15,[⟨⟨⟨2592,13824⟩,15,9,0,⟨209954,1119744⟩,0⟩,⟨32,512⟩,5,27⟩]⟩
theorem ok46 : RouteOK bank46 route46 = true := by decide
def bank47 : List Prog := [⟨96,512⟩]
def route47 : Route := ⟨⟨18432,32768⟩,9,15,[⟨⟨⟨7776,13824⟩,15,9,0,⟨629858,1119744⟩,0⟩,⟨96,512⟩,15,27⟩]⟩
theorem ok47 : RouteOK bank47 route47 = true := by decide
def bank48 : List Prog := [⟨384,2048⟩]
def route48 : Route := ⟨⟨22528,32768⟩,11,15,[⟨⟨⟨12672,18432⟩,15,11,0,⟨1026434,1492992⟩,0⟩,⟨384,2048⟩,6,9⟩]⟩
theorem ok48 : RouteOK bank48 route48 = true := by decide
def bank49 : List Prog := [⟨32,2048⟩]
def route49 : Route := ⟨⟨29184,32768⟩,11,15,[⟨⟨⟨16416,18432⟩,15,11,0,⟨1329698,1492992⟩,0⟩,⟨32,2048⟩,8,9⟩]⟩
theorem ok49 : RouteOK bank49 route49 = true := by decide
end Selector370Batch0
