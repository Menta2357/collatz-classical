import Selector370Core
open Pruned370
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Selector370Batch1
def bank50 : List Prog := [⟨7016,8192⟩]
def route50 : Route := ⟨⟨31200,32768⟩,13,15,[⟨⟨⟨23400,24576⟩,15,13,0,⟨1895402,1990656⟩,0⟩,⟨7016,8192⟩,2,3⟩]⟩
theorem ok50 : RouteOK bank50 route50 = true := by decide
def bank51 : List Prog := [⟨288,1024⟩]
def route51 : Route := ⟨⟨4480,36864⟩,10,12,[⟨⟨⟨3360,27648⟩,12,10,0,⟨272162,2239488⟩,0⟩,⟨288,1024⟩,3,27⟩]⟩
theorem ok51 : RouteOK bank51 route51 = true := by decide
def bank52 : List Prog := [⟨896,1024⟩]
def route52 : Route := ⟨⟨6656,36864⟩,10,12,[⟨⟨⟨4992,27648⟩,12,10,0,⟨404354,2239488⟩,0⟩,⟨896,1024⟩,4,27⟩]⟩
theorem ok52 : RouteOK bank52 route52 = true := by decide
def bank53 : List Prog := [⟨616,1024⟩]
def route53 : Route := ⟨⟨7648,36864⟩,10,12,[⟨⟨⟨5736,27648⟩,12,10,0,⟨464618,2239488⟩,0⟩,⟨616,1024⟩,5,27⟩]⟩
theorem ok53 : RouteOK bank53 route53 = true := by decide
def bank54 : List Prog := [⟨224,256⟩]
def route54 : Route := ⟨⟨15872,36864⟩,8,12,[⟨⟨⟨8928,20736⟩,12,8,0,⟨723170,1679616⟩,0⟩,⟨224,256⟩,34,81⟩]⟩
theorem ok54 : RouteOK bank54 route54 = true := by decide
def bank55 : List Prog := [⟨896,1024⟩]
def route55 : Route := ⟨⟨18944,36864⟩,10,12,[⟨⟨⟨14208,27648⟩,12,10,0,⟨1150850,2239488⟩,0⟩,⟨896,1024⟩,13,27⟩]⟩
theorem ok55 : RouteOK bank55 route55 = true := by decide
def bank56 : List Prog := [⟨896,1024⟩]
def route56 : Route := ⟨⟨27136,36864⟩,10,12,[⟨⟨⟨20352,27648⟩,12,10,0,⟨1648514,2239488⟩,0⟩,⟨896,1024⟩,19,27⟩]⟩
theorem ok56 : RouteOK bank56 route56 = true := by decide
def bank57 : List Prog := [⟨224,256⟩]
def route57 : Route := ⟨⟨28160,36864⟩,8,12,[⟨⟨⟨15840,20736⟩,12,8,0,⟨1283042,1679616⟩,0⟩,⟨224,256⟩,61,81⟩]⟩
theorem ok57 : RouteOK bank57 route57 = true := by decide
def bank58 : List Prog := [⟨224,256⟩]
def route58 : Route := ⟨⟨36352,36864⟩,8,12,[⟨⟨⟨20448,20736⟩,12,8,0,⟨1656290,1679616⟩,0⟩,⟨224,256⟩,79,81⟩]⟩
theorem ok58 : RouteOK bank58 route58 = true := by decide
def bank59 : List Prog := [⟨8,128⟩]
def route59 : Route := ⟨⟨1376,41472⟩,7,9,[⟨⟨⟨1032,31104⟩,9,7,0,⟨83594,2519424⟩,0⟩,⟨8,128⟩,8,243⟩]⟩
theorem ok59 : RouteOK bank59 route59 = true := by decide
def bank60 : List Prog := [⟨8,128⟩]
def route60 : Route := ⟨⟨5984,41472⟩,7,9,[⟨⟨⟨4488,31104⟩,9,7,0,⟨363530,2519424⟩,0⟩,⟨8,128⟩,35,243⟩]⟩
theorem ok60 : RouteOK bank60 route60 = true := by decide
def bank61 : List Prog := [⟨8,128⟩]
def route61 : Route := ⟨⟨24928,41472⟩,7,9,[⟨⟨⟨18696,31104⟩,9,7,0,⟨1514378,2519424⟩,0⟩,⟨8,128⟩,146,243⟩]⟩
theorem ok61 : RouteOK bank61 route61 = true := by decide
def bank62 : List Prog := [⟨8,128⟩]
def route62 : Route := ⟨⟨35680,41472⟩,7,9,[⟨⟨⟨26760,31104⟩,9,7,0,⟨2167562,2519424⟩,0⟩,⟨8,128⟩,209,243⟩]⟩
theorem ok62 : RouteOK bank62 route62 = true := by decide
def bank63 : List Prog := [⟨544,1024⟩]
def route63 : Route := ⟨⟨4608,49152⟩,10,14,[⟨⟨⟨2592,27648⟩,14,10,0,⟨209954,2239488⟩,0⟩,⟨544,1024⟩,2,27⟩]⟩
theorem ok63 : RouteOK bank63 route63 = true := by decide
def bank64 : List Prog := [⟨896,1024⟩]
def route64 : Route := ⟨⟨30720,49152⟩,10,14,[⟨⟨⟨17280,27648⟩,14,10,0,⟨1399682,2239488⟩,0⟩,⟨896,1024⟩,16,27⟩]⟩
theorem ok64 : RouteOK bank64 route64 = true := by decide
def bank65 : List Prog := [⟨224,256⟩]
def route65 : Route := ⟨⟨43008,49152⟩,8,14,[⟨⟨⟨18144,20736⟩,14,8,0,⟨1469666,1679616⟩,0⟩,⟨224,256⟩,70,81⟩]⟩
theorem ok65 : RouteOK bank65 route65 = true := by decide
def bank66 : List Prog := [⟨8,128⟩]
def route66 : Route := ⟨⟨3200,55296⟩,7,11,[⟨⟨⟨1800,31104⟩,11,7,0,⟨145802,2519424⟩,0⟩,⟨8,128⟩,14,243⟩]⟩
theorem ok66 : RouteOK bank66 route66 = true := by decide
def bank67 : List Prog := [⟨104,512⟩]
def route67 : Route := ⟨⟨7648,55296⟩,9,11,[⟨⟨⟨5736,41472⟩,11,9,0,⟨464618,3359232⟩,0⟩,⟨104,512⟩,11,81⟩]⟩
theorem ok67 : RouteOK bank67 route67 = true := by decide
def bank68 : List Prog := [⟨32,512⟩]
def route68 : Route := ⟨⟨13696,55296⟩,9,11,[⟨⟨⟨10272,41472⟩,11,9,0,⟨832034,3359232⟩,0⟩,⟨32,512⟩,20,81⟩]⟩
theorem ok68 : RouteOK bank68 route68 = true := by decide
def bank69 : List Prog := [⟨96,512⟩]
def route69 : Route := ⟨⟨26752,55296⟩,9,11,[⟨⟨⟨20064,41472⟩,11,9,0,⟨1625186,3359232⟩,0⟩,⟨96,512⟩,39,81⟩]⟩
theorem ok69 : RouteOK bank69 route69 = true := by decide
def bank70 : List Prog := [⟨96,512⟩]
def route70 : Route := ⟨⟨30848,55296⟩,9,11,[⟨⟨⟨23136,41472⟩,11,9,0,⟨1874018,3359232⟩,0⟩,⟨96,512⟩,45,81⟩]⟩
theorem ok70 : RouteOK bank70 route70 = true := by decide
def bank71 : List Prog := [⟨8,128⟩]
def route71 : Route := ⟨⟨48256,55296⟩,7,11,[⟨⟨⟨27144,31104⟩,11,7,0,⟨2198666,2519424⟩,0⟩,⟨8,128⟩,212,243⟩]⟩
theorem ok71 : RouteOK bank71 route71 = true := by decide
def bank72 : List Prog := [⟨384,2048⟩]
def route72 : Route := ⟨⟨512,73728⟩,11,13,[⟨⟨⟨384,55296⟩,13,11,0,⟨31106,4478976⟩,0⟩,⟨384,2048⟩,0,27⟩]⟩
theorem ok72 : RouteOK bank72 route72 = true := by decide
def bank73 : List Prog := [⟨96,512⟩]
def route73 : Route := ⟨⟨5632,73728⟩,9,13,[⟨⟨⟨3168,41472⟩,13,9,0,⟨256610,3359232⟩,0⟩,⟨96,512⟩,6,81⟩]⟩
theorem ok73 : RouteOK bank73 route73 = true := by decide
def bank74 : List Prog := [⟨384,2048⟩]
def route74 : Route := ⟨⟨25088,73728⟩,11,13,[⟨⟨⟨18816,55296⟩,13,11,0,⟨1524098,4478976⟩,0⟩,⟨384,2048⟩,9,27⟩]⟩
theorem ok74 : RouteOK bank74 route74 = true := by decide
def bank75 : List Prog := [⟨96,512⟩]
def route75 : Route := ⟨⟨30208,73728⟩,9,13,[⟨⟨⟨16992,41472⟩,13,9,0,⟨1376354,3359232⟩,0⟩,⟨96,512⟩,33,81⟩]⟩
theorem ok75 : RouteOK bank75 route75 = true := by decide
def bank76 : List Prog := [⟨8,128⟩]
def route76 : Route := ⟨⟨34304,73728⟩,7,13,[⟨⟨⟨14472,31104⟩,13,7,0,⟨1172234,2519424⟩,0⟩,⟨8,128⟩,113,243⟩]⟩
theorem ok76 : RouteOK bank76 route76 = true := by decide
def bank77 : List Prog := [⟨2016,2048⟩]
def route77 : Route := ⟨⟨35456,73728⟩,11,13,[⟨⟨⟨26592,55296⟩,13,11,0,⟨2153954,4478976⟩,0⟩,⟨2016,2048⟩,12,27⟩]⟩
theorem ok77 : RouteOK bank77 route77 = true := by decide
def bank78 : List Prog := [⟨32,512⟩]
def route78 : Route := ⟨⟨37376,73728⟩,9,13,[⟨⟨⟨21024,41472⟩,13,9,0,⟨1702946,3359232⟩,0⟩,⟨32,512⟩,41,81⟩]⟩
theorem ok78 : RouteOK bank78 route78 = true := by decide
def bank79 : List Prog := [⟨96,512⟩]
def route79 : Route := ⟨⟨46592,73728⟩,9,13,[⟨⟨⟨26208,41472⟩,13,9,0,⟨2122850,3359232⟩,0⟩,⟨96,512⟩,51,81⟩]⟩
theorem ok79 : RouteOK bank79 route79 = true := by decide
def bank80 : List Prog := [⟨1952,2048⟩]
def route80 : Route := ⟨⟨49024,73728⟩,11,13,[⟨⟨⟨36768,55296⟩,13,11,0,⟨2978210,4478976⟩,0⟩,⟨1952,2048⟩,17,27⟩]⟩
theorem ok80 : RouteOK bank80 route80 = true := by decide
def bank81 : List Prog := [⟨384,2048⟩]
def route81 : Route := ⟨⟨49664,73728⟩,11,13,[⟨⟨⟨37248,55296⟩,13,11,0,⟨3017090,4478976⟩,0⟩,⟨384,2048⟩,18,27⟩]⟩
theorem ok81 : RouteOK bank81 route81 = true := by decide
def bank82 : List Prog := [⟨96,512⟩]
def route82 : Route := ⟨⟨54784,73728⟩,9,13,[⟨⟨⟨30816,41472⟩,13,9,0,⟨2496098,3359232⟩,0⟩,⟨96,512⟩,60,81⟩]⟩
theorem ok82 : RouteOK bank82 route82 = true := by decide
def bank83 : List Prog := [⟨32,512⟩]
def route83 : Route := ⟨⟨61952,73728⟩,9,13,[⟨⟨⟨34848,41472⟩,13,9,0,⟨2822690,3359232⟩,0⟩,⟨32,512⟩,68,81⟩]⟩
theorem ok83 : RouteOK bank83 route83 = true := by decide
def bank84 : List Prog := [⟨224,256⟩]
def route84 : Route := ⟨⟨13952,82944⟩,8,10,[⟨⟨⟨10464,62208⟩,10,8,0,⟨847586,5038848⟩,0⟩,⟨224,256⟩,40,243⟩]⟩
theorem ok84 : RouteOK bank84 route84 = true := by decide
def bank85 : List Prog := [⟨224,256⟩]
def route85 : Route := ⟨⟨29312,82944⟩,8,10,[⟨⟨⟨21984,62208⟩,10,8,0,⟨1780706,5038848⟩,0⟩,⟨224,256⟩,85,243⟩]⟩
theorem ok85 : RouteOK bank85 route85 = true := by decide
def bank86 : List Prog := [⟨224,256⟩]
def route86 : Route := ⟨⟨59008,82944⟩,8,10,[⟨⟨⟨44256,62208⟩,10,8,0,⟨3584738,5038848⟩,0⟩,⟨224,256⟩,172,243⟩]⟩
theorem ok86 : RouteOK bank86 route86 = true := by decide
def bank87 : List Prog := [⟨224,256⟩]
def route87 : Route := ⟨⟨60032,82944⟩,8,10,[⟨⟨⟨45024,62208⟩,10,8,0,⟨3646946,5038848⟩,0⟩,⟨224,256⟩,175,243⟩]⟩
theorem ok87 : RouteOK bank87 route87 = true := by decide
def bank88 : List Prog := [⟨224,256⟩]
def route88 : Route := ⟨⟨80512,82944⟩,8,10,[⟨⟨⟨60384,62208⟩,10,8,0,⟨4891106,5038848⟩,0⟩,⟨224,256⟩,235,243⟩]⟩
theorem ok88 : RouteOK bank88 route88 = true := by decide
def bank89 : List Prog := []
def route89 : Route := ⟨⟨86364,93312⟩,7,7,[]⟩
theorem ok89 : RouteOK bank89 route89 = true := by decide
def bank90 : List Prog := [⟨32,512⟩]
def route90 : Route := ⟨⟨6144,98304⟩,9,15,[⟨⟨⟨2592,41472⟩,15,9,0,⟨209954,3359232⟩,0⟩,⟨32,512⟩,5,81⟩]⟩
theorem ok90 : RouteOK bank90 route90 = true := by decide
def bank91 : List Prog := [⟨96,512⟩]
def route91 : Route := ⟨⟨18432,98304⟩,9,15,[⟨⟨⟨7776,41472⟩,15,9,0,⟨629858,3359232⟩,0⟩,⟨96,512⟩,15,81⟩]⟩
theorem ok91 : RouteOK bank91 route91 = true := by decide
def bank92 : List Prog := [⟨32,2048⟩]
def route92 : Route := ⟨⟨29184,98304⟩,11,15,[⟨⟨⟨16416,55296⟩,15,11,0,⟨1329698,4478976⟩,0⟩,⟨32,2048⟩,8,27⟩]⟩
theorem ok92 : RouteOK bank92 route92 = true := by decide
def bank93 : List Prog := [⟨384,2048⟩]
def route93 : Route := ⟨⟨55296,98304⟩,11,15,[⟨⟨⟨31104,55296⟩,15,11,0,⟨2519426,4478976⟩,0⟩,⟨384,2048⟩,15,27⟩]⟩
theorem ok93 : RouteOK bank93 route93 = true := by decide
def bank94 : List Prog := [⟨8,128⟩]
def route94 : Route := ⟨⟨67584,98304⟩,7,15,[⟨⟨⟨21384,31104⟩,15,7,0,⟨1732106,2519424⟩,0⟩,⟨8,128⟩,167,243⟩]⟩
theorem ok94 : RouteOK bank94 route94 = true := by decide
def bank95 : List Prog := [⟨896,1024⟩]
def route95 : Route := ⟨⟨6656,110592⟩,10,12,[⟨⟨⟨4992,82944⟩,12,10,0,⟨404354,6718464⟩,0⟩,⟨896,1024⟩,4,81⟩]⟩
theorem ok95 : RouteOK bank95 route95 = true := by decide
def bank96 : List Prog := [⟨896,1024⟩]
def route96 : Route := ⟨⟨27136,110592⟩,10,12,[⟨⟨⟨20352,82944⟩,12,10,0,⟨1648514,6718464⟩,0⟩,⟨896,1024⟩,19,81⟩]⟩
theorem ok96 : RouteOK bank96 route96 = true := by decide
def bank97 : List Prog := [⟨896,1024⟩]
def route97 : Route := ⟨⟨68096,110592⟩,10,12,[⟨⟨⟨51072,82944⟩,12,10,0,⟨4136834,6718464⟩,0⟩,⟨896,1024⟩,49,81⟩]⟩
theorem ok97 : RouteOK bank97 route97 = true := by decide
def bank98 : List Prog := [⟨224,256⟩]
def route98 : Route := ⟨⟨110080,110592⟩,8,12,[⟨⟨⟨61920,62208⟩,12,8,0,⟨5015522,5038848⟩,0⟩,⟨224,256⟩,241,243⟩]⟩
theorem ok98 : RouteOK bank98 route98 = true := by decide
def bank99 : List Prog := [⟨8,128⟩]
def route99 : Route := ⟨⟨52576,124416⟩,7,9,[⟨⟨⟨39432,93312⟩,9,7,0,⟨3193994,7558272⟩,0⟩,⟨8,128⟩,308,729⟩]⟩
theorem ok99 : RouteOK bank99 route99 = true := by decide
end Selector370Batch1
