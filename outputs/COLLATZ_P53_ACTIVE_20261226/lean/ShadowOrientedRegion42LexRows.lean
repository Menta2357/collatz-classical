import ShadowOrientedRegion42V2
import ShadowOrientedRegionLexEntry
namespace ShadowOrientedRegion42LexRows
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open ShadowOrientedRegionLexMinimum
open ShadowOrientedRegionLexEntry (Row periodic pathOKLex pathSound)
open ShadowOrientedRegionEntryV2 (price priceAt)
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def valid (s : Row) : Bool :=
  periodic s.root &&
  decide (0<s.terminal.a ∧ 42*(s.terminal.a+1)≤(price s.root s.rev).a ∧
    42*s.terminal.d≤(price s.root s.rev).d) &&
  pathOKLex s.root s.rev (badArm s.root s.rev) s.terminal s.path

theorem exclude (s : Row) (ok : valid s=true) (t : Nat) : ¬LMin (s.root.at t) s.rev := by
  intro LM
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hr:=ok.1.1
  have ⟨pos,p0,p1⟩:=ok.1.2
  have H := hr
  simp only [periodic,decide_eq_true_eq] at H
  have P := priceAt s.root s.rev t H.1 H.2
  have regionPrice : 42*(s.terminal.at t+1)≤ShadowOrientedPrice43NarrowDual.score (s.root.at t) s.rev := by
    rw [←P]
    have L := Nat.mul_le_mul_right t p1
    unfold Prog.at
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc]
    omega
  have termPos : 0<s.terminal.at t := by unfold Prog.at; omega
  have init : ¬Converges ((badArm s.root s.rev).at t) := by
    rw [badValue]
    have M := LM.1.1
    cases R : s.rev
    · simp [R,value] at *; exact M.2
    · simp [R,value] at *; exact M.2
  have bad := pathSound hr ok.2 t LM init
  exact bad (ShadowOrientedRegion42V2.region LM.1 termPos regionPrice)


def row0 : Row := ⟨⟨127944593486,2507653251072⟩,false,⟨227457055087,4458050224128⟩,[⟨.backward,⟨2303002682761,45137758519296⟩⟩,
  ⟨.backward,⟨4606005365522,90275517038592⟩⟩,
  ⟨.backward,⟨3070670243681,60183678025728⟩⟩,
  ⟨.drop ⟨113728527543,2229025112064⟩,⟨341185582631,6687075336192⟩⟩,
  ⟨.backward,⟨227457055087,4458050224128⟩⟩]⟩
theorem ok0 : valid row0=true := by decide +kernel
theorem exclude0 (t : Nat) : ¬LMin (row0.root.at t) row0.rev := exclude row0 ok0 t

def row1 : Row := ⟨⟨1147540720094,2507653251072⟩,false,⟨2040072391279,4458050224128⟩,[⟨.backward,⟨20655732961705,45137758519296⟩⟩,
  ⟨.backward,⟨41311465923410,90275517038592⟩⟩,
  ⟨.backward,⟨27540977282273,60183678025728⟩⟩,
  ⟨.drop ⟨1020036195639,2229025112064⟩,⟨3060108586919,6687075336192⟩⟩,
  ⟨.backward,⟨2040072391279,4458050224128⟩⟩]⟩
theorem ok1 : valid row1=true := by decide +kernel
theorem exclude1 (t : Nat) : ¬LMin (row1.root.at t) row1.rev := exclude row1 ok1 t

def row2 : Row := ⟨⟨1213500665649,2507653251072⟩,false,⟨2915690136961,6025163444928⟩,[⟨.forward,⟨49146776958815,101559956668416⟩⟩,
  ⟨.forward,⟨73720165438223,152339935002624⟩⟩,
  ⟨.forward,⟨110580248157335,228509902503936⟩⟩,
  ⟨.forward,⟨165870372236003,342764853755904⟩⟩,
  ⟨.forward,⟨248805558354005,514147280633856⟩⟩,
  ⟨.forward,⟨373208337531008,771220920950784⟩⟩,
  ⟨.forward,⟨186604168765504,385610460475392⟩⟩,
  ⟨.forward,⟨93302084382752,192805230237696⟩⟩,
  ⟨.forward,⟨46651042191376,96402615118848⟩⟩,
  ⟨.forward,⟨23325521095688,48201307559424⟩⟩,
  ⟨.forward,⟨11662760547844,24100653779712⟩⟩,
  ⟨.forward,⟨5831380273922,12050326889856⟩⟩,
  ⟨.forward,⟨2915690136961,6025163444928⟩⟩]⟩
theorem ok2 : valid row2=true := by decide +kernel
theorem exclude2 (t : Nat) : ¬LMin (row2.root.at t) row2.rev := exclude row2 ok2 t

def row3 : Row := ⟨⟨110824289630,2507653251072⟩,false,⟨197020959343,4458050224128⟩,[⟨.backward,⟨1994837213353,45137758519296⟩⟩,
  ⟨.backward,⟨3989674426706,90275517038592⟩⟩,
  ⟨.backward,⟨2659782951137,60183678025728⟩⟩,
  ⟨.drop ⟨98510479671,2229025112064⟩,⟨295531439015,6687075336192⟩⟩,
  ⟨.backward,⟨197020959343,4458050224128⟩⟩]⟩
theorem ok3 : valid row3=true := by decide +kernel
theorem exclude3 (t : Nat) : ¬LMin (row3.root.at t) row3.rev := exclude row3 ok3 t

def row4 : Row := ⟨⟨1523362110362,2507653251072⟩,false,⟨2708199307311,4458050224128⟩,[⟨.backward,⟨27420517986529,45137758519296⟩⟩,
  ⟨.backward,⟨54841035973058,90275517038592⟩⟩,
  ⟨.backward,⟨36560690648705,60183678025728⟩⟩,
  ⟨.drop ⟨1354099653655,2229025112064⟩,⟨4062298960967,6687075336192⟩⟩,
  ⟨.backward,⟨2708199307311,4458050224128⟩⟩]⟩
theorem ok4 : valid row4=true := by decide +kernel
theorem exclude4 (t : Nat) : ¬LMin (row4.root.at t) row4.rev := exclude row4 ok4 t

def row5 : Row := ⟨⟨1753721589927,2507653251072⟩,true,⟨493234197167,705277476864⟩,[⟨.forward,⟨7891747154675,11284439629824⟩⟩,
  ⟨.forward,⟨11837620732013,16926659444736⟩⟩,
  ⟨.forward,⟨17756431098020,25389989167104⟩⟩,
  ⟨.forward,⟨8878215549010,12694994583552⟩⟩,
  ⟨.forward,⟨4439107774505,6347497291776⟩⟩,
  ⟨.drop ⟨164411399055,235092492288⟩,⟨493234197167,705277476864⟩⟩]⟩
theorem ok5 : valid row5=true := by decide +kernel
theorem exclude5 (t : Nat) : ¬LMin (row5.root.at t) row5.rev := exclude row5 ok5 t

def row6 : Row := ⟨⟨1876200734865,2507653251072⟩,true,⟨527681456681,705277476864⟩,[⟨.forward,⟨8442903306896,11284439629824⟩⟩,
  ⟨.forward,⟨4221451653448,5642219814912⟩⟩,
  ⟨.forward,⟨2110725826724,2821109907456⟩⟩,
  ⟨.forward,⟨1055362913362,1410554953728⟩⟩,
  ⟨.forward,⟨527681456681,705277476864⟩⟩]⟩
theorem ok6 : valid row6=true := by decide +kernel
theorem exclude6 (t : Nat) : ¬LMin (row6.root.at t) row6.rev := exclude row6 ok6 t

def row7 : Row := ⟨⟨1300026117295,2507653251072⟩,true,⟨260298808459,502096953744⟩,[⟨.forward,⟨5850117527831,11284439629824⟩⟩,
  ⟨.forward,⟨8775176291747,16926659444736⟩⟩,
  ⟨.forward,⟨13162764437621,25389989167104⟩⟩,
  ⟨.forward,⟨19744146656432,38084983750656⟩⟩,
  ⟨.forward,⟨9872073328216,19042491875328⟩⟩,
  ⟨.forward,⟨4936036664108,9521245937664⟩⟩,
  ⟨.forward,⟨2468018332054,4760622968832⟩⟩,
  ⟨.forward,⟨1234009166027,2380311484416⟩⟩,
  ⟨.forward,⟨1851013749041,3570467226624⟩⟩,
  ⟨.forward,⟨2776520623562,5355700839936⟩⟩,
  ⟨.forward,⟨1388260311781,2677850419968⟩⟩,
  ⟨.forward,⟨2082390467672,4016775629952⟩⟩,
  ⟨.forward,⟨1041195233836,2008387814976⟩⟩,
  ⟨.forward,⟨520597616918,1004193907488⟩⟩,
  ⟨.forward,⟨260298808459,502096953744⟩⟩]⟩
theorem ok7 : valid row7=true := by decide +kernel
theorem exclude7 (t : Nat) : ¬LMin (row7.root.at t) row7.rev := exclude row7 ok7 t

def row8 : Row := ⟨⟨392278348225,2507653251072⟩,true,⟨82746214079,528958107648⟩,[⟨.forward,⟨1765252567016,11284439629824⟩⟩,
  ⟨.forward,⟨882626283508,5642219814912⟩⟩,
  ⟨.forward,⟨441313141754,2821109907456⟩⟩,
  ⟨.forward,⟨220656570877,1410554953728⟩⟩,
  ⟨.forward,⟨330984856316,2115832430592⟩⟩,
  ⟨.forward,⟨165492428158,1057916215296⟩⟩,
  ⟨.forward,⟨82746214079,528958107648⟩⟩]⟩
theorem ok8 : valid row8=true := by decide +kernel
theorem exclude8 (t : Nat) : ¬LMin (row8.root.at t) row8.rev := exclude row8 ok8 t

def row9 : Row := ⟨⟨1869007498415,2507653251072⟩,false,⟨3322679997183,4458050224128⟩,[⟨.backward,⟨33642134971483,45137758519296⟩⟩,
  ⟨.backward,⟨67284269942966,90275517038592⟩⟩,
  ⟨.backward,⟨44856179961977,60183678025728⟩⟩,
  ⟨.drop ⟨1661339998591,2229025112064⟩,⟨4984019995775,6687075336192⟩⟩,
  ⟨.backward,⟨3322679997183,4458050224128⟩⟩]⟩
theorem ok9 : valid row9=true := by decide +kernel
theorem exclude9 (t : Nat) : ¬LMin (row9.root.at t) row9.rev := exclude row9 ok9 t

def row10 : Row := ⟨⟨2063864998031,2507653251072⟩,false,⟨3719151741601,4518872583696⟩,[⟨.forward,⟨83586532420286,101559956668416⟩⟩,
  ⟨.forward,⟨41793266210143,50779978334208⟩⟩,
  ⟨.forward,⟨62689899315215,76169967501312⟩⟩,
  ⟨.forward,⟨94034848972823,114254951251968⟩⟩,
  ⟨.forward,⟨141052273459235,171382426877952⟩⟩,
  ⟨.forward,⟨211578410188853,257073640316928⟩⟩,
  ⟨.forward,⟨317367615283280,385610460475392⟩⟩,
  ⟨.forward,⟨158683807641640,192805230237696⟩⟩,
  ⟨.forward,⟨79341903820820,96402615118848⟩⟩,
  ⟨.forward,⟨39670951910410,48201307559424⟩⟩,
  ⟨.forward,⟨19835475955205,24100653779712⟩⟩,
  ⟨.forward,⟨29753213932808,36150980669568⟩⟩,
  ⟨.forward,⟨14876606966404,18075490334784⟩⟩,
  ⟨.forward,⟨7438303483202,9037745167392⟩⟩,
  ⟨.forward,⟨3719151741601,4518872583696⟩⟩]⟩
theorem ok10 : valid row10=true := by decide +kernel
theorem exclude10 (t : Nat) : ¬LMin (row10.root.at t) row10.rev := exclude row10 ok10 t

def row11 : Row := ⟨⟨1217422561534,2507653251072⟩,true,⟨270538347007,557256278016⟩,[⟨.forward,⟨1826133842302,3761479876608⟩⟩,
  ⟨.forward,⟨913066921151,1880739938304⟩⟩,
  ⟨.backward,⟨608711280767,1253826625536⟩⟩,
  ⟨.backward,⟨405807520511,835884417024⟩⟩,
  ⟨.backward,⟨270538347007,557256278016⟩⟩]⟩
theorem ok11 : valid row11=true := by decide +kernel
theorem exclude11 (t : Nat) : ¬LMin (row11.root.at t) row11.rev := exclude row11 ok11 t

def row12 : Row := ⟨⟨964470614063,2507653251072⟩,true,⟨193111929287,502096953744⟩,[⟨.forward,⟨4340117763287,11284439629824⟩⟩,
  ⟨.forward,⟨6510176644931,16926659444736⟩⟩,
  ⟨.forward,⟨9765264967397,25389989167104⟩⟩,
  ⟨.forward,⟨14647897451096,38084983750656⟩⟩,
  ⟨.forward,⟨7323948725548,19042491875328⟩⟩,
  ⟨.forward,⟨3661974362774,9521245937664⟩⟩,
  ⟨.forward,⟨1830987181387,4760622968832⟩⟩,
  ⟨.forward,⟨2746480772081,7140934453248⟩⟩,
  ⟨.forward,⟨4119721158122,10711401679872⟩⟩,
  ⟨.forward,⟨2059860579061,5355700839936⟩⟩,
  ⟨.forward,⟨3089790868592,8033551259904⟩⟩,
  ⟨.forward,⟨1544895434296,4016775629952⟩⟩,
  ⟨.forward,⟨772447717148,2008387814976⟩⟩,
  ⟨.forward,⟨386223858574,1004193907488⟩⟩,
  ⟨.forward,⟨193111929287,502096953744⟩⟩]⟩
theorem ok12 : valid row12=true := by decide +kernel
theorem exclude12 (t : Nat) : ¬LMin (row12.root.at t) row12.rev := exclude row12 ok12 t

def row13 : Row := ⟨⟨2238079001871,2507653251072⟩,true,⟨597494967907,669462604992⟩,[⟨.forward,⟨10071355508423,11284439629824⟩⟩,
  ⟨.forward,⟨15107033262635,16926659444736⟩⟩,
  ⟨.forward,⟨22660549893953,25389989167104⟩⟩,
  ⟨.forward,⟨33990824840930,38084983750656⟩⟩,
  ⟨.forward,⟨16995412420465,19042491875328⟩⟩,
  ⟨.forward,⟨25493118630698,28563737812992⟩⟩,
  ⟨.forward,⟨12746559315349,14281868906496⟩⟩,
  ⟨.forward,⟨19119838973024,21422803359744⟩⟩,
  ⟨.forward,⟨9559919486512,10711401679872⟩⟩,
  ⟨.forward,⟨4779959743256,5355700839936⟩⟩,
  ⟨.forward,⟨2389979871628,2677850419968⟩⟩,
  ⟨.forward,⟨1194989935814,1338925209984⟩⟩,
  ⟨.forward,⟨597494967907,669462604992⟩⟩]⟩
theorem ok13 : valid row13=true := by decide +kernel
theorem exclude13 (t : Nat) : ¬LMin (row13.root.at t) row13.rev := exclude row13 ok13 t

def row14 : Row := ⟨⟨1808619276751,2507653251072⟩,true,⟨362132295983,502096953744⟩,[⟨.forward,⟨8138786745383,11284439629824⟩⟩,
  ⟨.forward,⟨12208180118075,16926659444736⟩⟩,
  ⟨.forward,⟨18312270177113,25389989167104⟩⟩,
  ⟨.forward,⟨27468405265670,38084983750656⟩⟩,
  ⟨.forward,⟨13734202632835,19042491875328⟩⟩,
  ⟨.forward,⟨20601303949253,28563737812992⟩⟩,
  ⟨.forward,⟨30901955923880,42845606719488⟩⟩,
  ⟨.forward,⟨15450977961940,21422803359744⟩⟩,
  ⟨.forward,⟨7725488980970,10711401679872⟩⟩,
  ⟨.forward,⟨3862744490485,5355700839936⟩⟩,
  ⟨.forward,⟨5794116735728,8033551259904⟩⟩,
  ⟨.forward,⟨2897058367864,4016775629952⟩⟩,
  ⟨.forward,⟨1448529183932,2008387814976⟩⟩,
  ⟨.forward,⟨724264591966,1004193907488⟩⟩,
  ⟨.forward,⟨362132295983,502096953744⟩⟩]⟩
theorem ok14 : valid row14=true := by decide +kernel
theorem exclude14 (t : Nat) : ¬LMin (row14.root.at t) row14.rev := exclude row14 ok14 t

def row15 : Row := ⟨⟨1525087705859,2507653251072⟩,true,⟨271432846087,446308403328⟩,[⟨.forward,⟨6862894676369,11284439629824⟩⟩,
  ⟨.forward,⟨10294342014554,16926659444736⟩⟩,
  ⟨.forward,⟨5147171007277,8463329722368⟩⟩,
  ⟨.forward,⟨7720756510916,12694994583552⟩⟩,
  ⟨.forward,⟨3860378255458,6347497291776⟩⟩,
  ⟨.forward,⟨1930189127729,3173748645888⟩⟩,
  ⟨.forward,⟨2895283691594,4760622968832⟩⟩,
  ⟨.forward,⟨1447641845797,2380311484416⟩⟩,
  ⟨.forward,⟨2171462768696,3570467226624⟩⟩,
  ⟨.forward,⟨1085731384348,1785233613312⟩⟩,
  ⟨.forward,⟨542865692174,892616806656⟩⟩,
  ⟨.forward,⟨271432846087,446308403328⟩⟩]⟩
theorem ok15 : valid row15=true := by decide +kernel
theorem exclude15 (t : Nat) : ¬LMin (row15.root.at t) row15.rev := exclude row15 ok15 t

def row16 : Row := ⟨⟨1412382012591,2507653251072⟩,true,⟨377060481145,669462604992⟩,[⟨.forward,⟨6355719056663,11284439629824⟩⟩,
  ⟨.forward,⟨9533578584995,16926659444736⟩⟩,
  ⟨.forward,⟨14300367877493,25389989167104⟩⟩,
  ⟨.forward,⟨21450551816240,38084983750656⟩⟩,
  ⟨.forward,⟨10725275908120,19042491875328⟩⟩,
  ⟨.forward,⟨5362637954060,9521245937664⟩⟩,
  ⟨.forward,⟨2681318977030,4760622968832⟩⟩,
  ⟨.forward,⟨1340659488515,2380311484416⟩⟩,
  ⟨.forward,⟨2010989232773,3570467226624⟩⟩,
  ⟨.forward,⟨3016483849160,5355700839936⟩⟩,
  ⟨.forward,⟨1508241924580,2677850419968⟩⟩,
  ⟨.forward,⟨754120962290,1338925209984⟩⟩,
  ⟨.forward,⟨377060481145,669462604992⟩⟩]⟩
theorem ok16 : valid row16=true := by decide +kernel
theorem exclude16 (t : Nat) : ¬LMin (row16.root.at t) row16.rev := exclude row16 ok16 t
end ShadowOrientedRegion42LexRows
