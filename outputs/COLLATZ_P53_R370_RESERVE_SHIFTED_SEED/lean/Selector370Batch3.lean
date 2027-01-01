import Selector370Core
open Pruned370
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Selector370Batch3
def bank150 : List Prog := [⟨384,2048⟩]
def route150 : Route := ⟨⟨219136,294912⟩,11,15,[⟨⟨⟨123264,165888⟩,15,11,0,⟨9984386,13436928⟩,0⟩,⟨384,2048⟩,60,81⟩]⟩
theorem ok150 : RouteOK bank150 route150 = true := by decide
def bank151 : List Prog := [⟨96,512⟩]
def route151 : Route := ⟨⟨247808,294912⟩,9,15,[⟨⟨⟨104544,124416⟩,15,9,0,⟨8468066,10077696⟩,0⟩,⟨96,512⟩,204,243⟩]⟩
theorem ok151 : RouteOK bank151 route151 = true := by decide
def bank152 : List Prog := [⟨32,512⟩]
def route152 : Route := ⟨⟨268288,294912⟩,9,15,[⟨⟨⟨113184,124416⟩,15,9,0,⟨9167906,10077696⟩,0⟩,⟨32,512⟩,221,243⟩]⟩
theorem ok152 : RouteOK bank152 route152 = true := by decide
def bank153 : List Prog := [⟨224,256⟩]
def route153 : Route := ⟨⟨48640,331776⟩,8,12,[⟨⟨⟨27360,186624⟩,12,8,0,⟨2216162,15116544⟩,0⟩,⟨224,256⟩,106,729⟩]⟩
theorem ok153 : RouteOK bank153 route153 = true := by decide
def bank154 : List Prog := [⟨896,1024⟩]
def route154 : Route := ⟨⟨104960,331776⟩,10,12,[⟨⟨⟨78720,248832⟩,12,10,0,⟨6376322,20155392⟩,0⟩,⟨896,1024⟩,76,243⟩]⟩
theorem ok154 : RouteOK bank154 route154 = true := by decide
def bank155 : List Prog := [⟨896,1024⟩]
def route155 : Route := ⟨⟨117248,331776⟩,10,12,[⟨⟨⟨87936,248832⟩,12,10,0,⟨7122818,20155392⟩,0⟩,⟨896,1024⟩,85,243⟩]⟩
theorem ok155 : RouteOK bank155 route155 = true := by decide
def bank156 : List Prog := [⟨896,1024⟩]
def route156 : Route := ⟨⟨297472,331776⟩,10,12,[⟨⟨⟨223104,248832⟩,12,10,0,⟨18071426,20155392⟩,0⟩,⟨896,1024⟩,217,243⟩]⟩
theorem ok156 : RouteOK bank156 route156 = true := by decide
def bank157 : List Prog := [⟨8,128⟩]
def route157 : Route := ⟨⟨232288,373248⟩,7,9,[⟨⟨⟨174216,279936⟩,9,7,0,⟨14111498,22674816⟩,0⟩,⟨8,128⟩,1361,2187⟩]⟩
theorem ok157 : RouteOK bank157 route157 = true := by decide
def bank158 : List Prog := []
def route158 : Route := ⟨⟨81312,393216⟩,17,17,[]⟩
theorem ok158 : RouteOK bank158 route158 = true := by decide
def bank159 : List Prog := [⟨224,256⟩,⟨252,288⟩]
def route159 : Route := ⟨⟨85561,393216⟩,8,17,[⟨⟨⟨15228,69984⟩,17,5,0,⟨1233470,5668704⟩,0⟩,⟨252,288⟩,52,243⟩,⟨⟨⟨13536,62208⟩,5,8,0,⟨1096418,5038848⟩,0⟩,⟨224,256⟩,52,243⟩]⟩
theorem ok159 : RouteOK bank159 route159 = true := by decide
def bank160 : List Prog := [⟨896,1024⟩]
def route160 : Route := ⟨⟨79872,442368⟩,10,14,[⟨⟨⟨44928,248832⟩,14,10,0,⟨3639170,20155392⟩,0⟩,⟨896,1024⟩,43,243⟩]⟩
theorem ok160 : RouteOK bank160 route160 = true := by decide
def bank161 : List Prog := [⟨896,1024⟩]
def route161 : Route := ⟨⟨96256,442368⟩,10,14,[⟨⟨⟨54144,248832⟩,14,10,0,⟨4385666,20155392⟩,0⟩,⟨896,1024⟩,52,243⟩]⟩
theorem ok161 : RouteOK bank161 route161 = true := by decide
def bank162 : List Prog := [⟨896,1024⟩]
def route162 : Route := ⟨⟨178176,442368⟩,10,14,[⟨⟨⟨100224,248832⟩,14,10,0,⟨8118146,20155392⟩,0⟩,⟨896,1024⟩,97,243⟩]⟩
theorem ok162 : RouteOK bank162 route162 = true := by decide
def bank163 : List Prog := [⟨896,1024⟩]
def route163 : Route := ⟨⟨276480,442368⟩,10,14,[⟨⟨⟨155520,248832⟩,14,10,0,⟨12597122,20155392⟩,0⟩,⟨896,1024⟩,151,243⟩]⟩
theorem ok163 : RouteOK bank163 route163 = true := by decide
def bank164 : List Prog := [⟨224,256⟩]
def route164 : Route := ⟨⟨337920,442368⟩,8,14,[⟨⟨⟨142560,186624⟩,14,8,0,⟨11547362,15116544⟩,0⟩,⟨224,256⟩,556,729⟩]⟩
theorem ok164 : RouteOK bank164 route164 = true := by decide
def bank165 : List Prog := [⟨224,256⟩]
def route165 : Route := ⟨⟨387072,442368⟩,8,14,[⟨⟨⟨163296,186624⟩,14,8,0,⟨13226978,15116544⟩,0⟩,⟨224,256⟩,637,729⟩]⟩
theorem ok165 : RouteOK bank165 route165 = true := by decide
def bank166 : List Prog := [⟨96,512⟩]
def route166 : Route := ⟨⟨39040,497664⟩,9,11,[⟨⟨⟨29280,373248⟩,11,9,0,⟨2371682,30233088⟩,0⟩,⟨96,512⟩,57,729⟩]⟩
theorem ok166 : RouteOK bank166 route166 = true := by decide
def bank167 : List Prog := [⟨8,128⟩]
def route167 : Route := ⟨⟨58496,497664⟩,7,11,[⟨⟨⟨32904,279936⟩,11,7,0,⟨2665226,22674816⟩,0⟩,⟨8,128⟩,257,2187⟩]⟩
theorem ok167 : RouteOK bank167 route167 = true := by decide
def bank168 : List Prog := [⟨166,512⟩]
def route168 : Route := ⟨⟨232328,497664⟩,9,11,[⟨⟨⟨174246,373248⟩,11,9,0,⟨14113928,30233088⟩,0⟩,⟨166,512⟩,340,729⟩]⟩
theorem ok168 : RouteOK bank168 route168 = true := by decide
def bank169 : List Prog := [⟨96,512⟩]
def route169 : Route := ⟨⟨307328,497664⟩,9,11,[⟨⟨⟨230496,373248⟩,11,9,0,⟨18670178,30233088⟩,0⟩,⟨96,512⟩,450,729⟩]⟩
theorem ok169 : RouteOK bank169 route169 = true := by decide
def bank170 : List Prog := [⟨8,128⟩,⟨12,192⟩]
def route170 : Route := ⟨⟨84550,524288⟩,7,19,[⟨⟨⟨2508,15552⟩,19,6,0,⟨203150,1259712⟩,0⟩,⟨12,192⟩,13,81⟩,⟨⟨⟨1672,10368⟩,6,7,0,⟨135434,839808⟩,0⟩,⟨8,128⟩,13,81⟩]⟩
theorem ok170 : RouteOK bank170 route170 = true := by decide
def bank171 : List Prog := [⟨6,64⟩]
def route171 : Route := ⟨⟨505478,524288⟩,6,19,[⟨⟨⟨4998,5184⟩,19,6,0,⟨404840,419904⟩,0⟩,⟨6,64⟩,78,81⟩]⟩
theorem ok171 : RouteOK bank171 route171 = true := by decide
def bank172 : List Prog := [⟨384,2048⟩]
def route172 : Route := ⟨⟨49664,663552⟩,11,13,[⟨⟨⟨37248,497664⟩,13,11,0,⟨3017090,40310784⟩,0⟩,⟨384,2048⟩,18,243⟩]⟩
theorem ok172 : RouteOK bank172 route172 = true := by decide
def bank173 : List Prog := [⟨384,2048⟩]
def route173 : Route := ⟨⟨74240,663552⟩,11,13,[⟨⟨⟨55680,497664⟩,13,11,0,⟨4510082,40310784⟩,0⟩,⟨384,2048⟩,27,243⟩]⟩
theorem ok173 : RouteOK bank173 route173 = true := by decide
def bank174 : List Prog := [⟨96,512⟩]
def route174 : Route := ⟨⟨153088,663552⟩,9,13,[⟨⟨⟨86112,373248⟩,13,9,0,⟨6975074,30233088⟩,0⟩,⟨96,512⟩,168,729⟩]⟩
theorem ok174 : RouteOK bank174 route174 = true := by decide
def bank175 : List Prog := [⟨8,128⟩]
def route175 : Route := ⟨⟨239104,663552⟩,7,13,[⟨⟨⟨100872,279936⟩,13,7,0,⟨8170634,22674816⟩,0⟩,⟨8,128⟩,788,2187⟩]⟩
theorem ok175 : RouteOK bank175 route175 = true := by decide
def bank176 : List Prog := [⟨384,2048⟩]
def route176 : Route := ⟨⟨270848,663552⟩,11,13,[⟨⟨⟨203136,497664⟩,13,11,0,⟨16454018,40310784⟩,0⟩,⟨384,2048⟩,99,243⟩]⟩
theorem ok176 : RouteOK bank176 route176 = true := by decide
def bank177 : List Prog := [⟨8,128⟩]
def route177 : Route := ⟨⟨353792,663552⟩,7,13,[⟨⟨⟨149256,279936⟩,13,7,0,⟨12089738,22674816⟩,0⟩,⟨8,128⟩,1166,2187⟩]⟩
theorem ok177 : RouteOK bank177 route177 = true := by decide
def bank178 : List Prog := [⟨384,2048⟩]
def route178 : Route := ⟨⟨377344,663552⟩,11,13,[⟨⟨⟨283008,497664⟩,13,11,0,⟨22923650,40310784⟩,0⟩,⟨384,2048⟩,138,243⟩]⟩
theorem ok178 : RouteOK bank178 route178 = true := by decide
def bank179 : List Prog := [⟨32,512⟩]
def route179 : Route := ⟨⟨463360,663552⟩,9,13,[⟨⟨⟨260640,373248⟩,13,9,0,⟨21111842,30233088⟩,0⟩,⟨32,512⟩,509,729⟩]⟩
theorem ok179 : RouteOK bank179 route179 = true := by decide
def bank180 : List Prog := [⟨384,2048⟩]
def route180 : Route := ⟨⟨524800,663552⟩,11,13,[⟨⟨⟨393600,497664⟩,13,11,0,⟨31881602,40310784⟩,0⟩,⟨384,2048⟩,192,243⟩]⟩
theorem ok180 : RouteOK bank180 route180 = true := by decide
def bank181 : List Prog := [⟨96,512⟩]
def route181 : Route := ⟨⟨570880,663552⟩,9,13,[⟨⟨⟨321120,373248⟩,13,9,0,⟨26010722,30233088⟩,0⟩,⟨96,512⟩,627,729⟩]⟩
theorem ok181 : RouteOK bank181 route181 = true := by decide
def bank182 : List Prog := []
def route182 : Route := ⟨⟨162624,786432⟩,18,18,[]⟩
theorem ok182 : RouteOK bank182 route182 = true := by decide
def bank183 : List Prog := [⟨8,128⟩,⟨12,192⟩]
def route183 : Route := ⟨⟨767622,786432⟩,7,18,[⟨⟨⟨15180,15552⟩,18,6,0,⟨1229582,1259712⟩,0⟩,⟨12,192⟩,79,81⟩,⟨⟨⟨10120,10368⟩,6,7,0,⟨819722,839808⟩,0⟩,⟨8,128⟩,79,81⟩]⟩
theorem ok183 : RouteOK bank183 route183 = true := by decide
def bank184 : List Prog := [⟨32,512⟩]
def route184 : Route := ⟨⟨6144,884736⟩,9,15,[⟨⟨⟨2592,373248⟩,15,9,0,⟨209954,30233088⟩,0⟩,⟨32,512⟩,5,729⟩]⟩
theorem ok184 : RouteOK bank184 route184 = true := by decide
def bank185 : List Prog := [⟨384,2048⟩]
def route185 : Route := ⟨⟨55296,884736⟩,11,15,[⟨⟨⟨31104,497664⟩,15,11,0,⟨2519426,40310784⟩,0⟩,⟨384,2048⟩,15,243⟩]⟩
theorem ok185 : RouteOK bank185 route185 = true := by decide
def bank186 : List Prog := [⟨8,128⟩]
def route186 : Route := ⟨⟨67584,884736⟩,7,15,[⟨⟨⟨21384,279936⟩,15,7,0,⟨1732106,22674816⟩,0⟩,⟨8,128⟩,167,2187⟩]⟩
theorem ok186 : RouteOK bank186 route186 = true := by decide
def bank187 : List Prog := [⟨8,128⟩]
def route187 : Route := ⟨⟨165888,884736⟩,7,15,[⟨⟨⟨52488,279936⟩,15,7,0,⟨4251530,22674816⟩,0⟩,⟨8,128⟩,410,2187⟩]⟩
theorem ok187 : RouteOK bank187 route187 = true := by decide
def bank188 : List Prog := [⟨384,2048⟩]
def route188 : Route := ⟨⟨219136,884736⟩,11,15,[⟨⟨⟨123264,497664⟩,15,11,0,⟨9984386,40310784⟩,0⟩,⟨384,2048⟩,60,243⟩]⟩
theorem ok188 : RouteOK bank188 route188 = true := by decide
def bank189 : List Prog := [⟨8,128⟩]
def route189 : Route := ⟨⟨362496,884736⟩,7,15,[⟨⟨⟨114696,279936⟩,15,7,0,⟨9290378,22674816⟩,0⟩,⟨8,128⟩,896,2187⟩]⟩
theorem ok189 : RouteOK bank189 route189 = true := by decide
def bank190 : List Prog := [⟨384,2048⟩]
def route190 : Route := ⟨⟨448512,884736⟩,11,15,[⟨⟨⟨252288,497664⟩,15,11,0,⟨20435330,40310784⟩,0⟩,⟨384,2048⟩,123,243⟩]⟩
theorem ok190 : RouteOK bank190 route190 = true := by decide
def bank191 : List Prog := [⟨32,512⟩]
def route191 : Route := ⟨⟨497664,884736⟩,9,15,[⟨⟨⟨209952,373248⟩,15,9,0,⟨17006114,30233088⟩,0⟩,⟨32,512⟩,410,729⟩]⟩
theorem ok191 : RouteOK bank191 route191 = true := by decide
def bank192 : List Prog := [⟨96,512⟩]
def route192 : Route := ⟨⟨509952,884736⟩,9,15,[⟨⟨⟨215136,373248⟩,15,9,0,⟨17426018,30233088⟩,0⟩,⟨96,512⟩,420,729⟩]⟩
theorem ok192 : RouteOK bank192 route192 = true := by decide
def bank193 : List Prog := [⟨96,512⟩]
def route193 : Route := ⟨⟨608256,884736⟩,9,15,[⟨⟨⟨256608,373248⟩,15,9,0,⟨20785250,30233088⟩,0⟩,⟨96,512⟩,501,729⟩]⟩
theorem ok193 : RouteOK bank193 route193 = true := by decide
def bank194 : List Prog := [⟨384,2048⟩]
def route194 : Route := ⟨⟨743424,884736⟩,11,15,[⟨⟨⟨418176,497664⟩,15,11,0,⟨33872258,40310784⟩,0⟩,⟨384,2048⟩,204,243⟩]⟩
theorem ok194 : RouteOK bank194 route194 = true := by decide
def bank195 : List Prog := [⟨96,512⟩]
def route195 : Route := ⟨⟨804864,884736⟩,9,15,[⟨⟨⟨339552,373248⟩,15,9,0,⟨27503714,30233088⟩,0⟩,⟨96,512⟩,663,729⟩]⟩
theorem ok195 : RouteOK bank195 route195 = true := by decide
def bank196 : List Prog := [⟨896,1024⟩]
def route196 : Route := ⟨⟨240128,995328⟩,10,12,[⟨⟨⟨180096,746496⟩,12,10,0,⟨14587778,60466176⟩,0⟩,⟨896,1024⟩,175,729⟩]⟩
theorem ok196 : RouteOK bank196 route196 = true := by decide
def bank197 : List Prog := [⟨896,1024⟩]
def route197 : Route := ⟨⟨338432,995328⟩,10,12,[⟨⟨⟨253824,746496⟩,12,10,0,⟨20559746,60466176⟩,0⟩,⟨896,1024⟩,247,729⟩]⟩
theorem ok197 : RouteOK bank197 route197 = true := by decide
def bank198 : List Prog := [⟨224,256⟩]
def route198 : Route := ⟨⟨552448,995328⟩,8,12,[⟨⟨⟨310752,559872⟩,12,8,0,⟨25170914,45349632⟩,0⟩,⟨224,256⟩,1213,2187⟩]⟩
theorem ok198 : RouteOK bank198 route198 = true := by decide
def bank199 : List Prog := [⟨896,1024⟩]
def route199 : Route := ⟨⟨801280,995328⟩,10,12,[⟨⟨⟨600960,746496⟩,12,10,0,⟨48677762,60466176⟩,0⟩,⟨896,1024⟩,586,729⟩]⟩
theorem ok199 : RouteOK bank199 route199 = true := by decide
end Selector370Batch3
