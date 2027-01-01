import ShadowOrientedRegion42Fresh128Rows
namespace ShadowOrientedRegion42SaturationRowsV2
open ShadowOrientedRegion42VetoFrontierRows ShadowOrientedPrice43NarrowDual ShadowOrientedChecker ShadowOrientedMinimum
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowOrientedRegionEntryV2 (price priceAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem excludeOriginal (root : Prog) (rev : Bool) (path : List ShadowOrientedRegion42VetoFrontierRows.Link)
    (periodic : root.d%8192=0 ∧ root.d%3=0)
    (ok : ShadowOrientedRegion42VetoFrontierRows.pathOK (price root rev) true (badArm root rev) (goodArm root rev) path=true)
    (t : Nat) : ¬WMin (root.at t) rev := by
  intro LM
  have P := priceAt root rev t periodic.1 periodic.2
  have B : (price root rev).at t≤score (root.at t) rev := by rw [P]; exact Nat.le_refl _
  have init : State (badArm root rev) true t := by
    change ¬Converges ((badArm root rev).at t)
    rw [badValue]
    cases R : rev
    · simp [R,value] at *; exact LM.1.2
    · simp [R,value] at *; exact LM.1.2
  have fail := ShadowOrientedRegion42VetoFrontierRows.pathSound ok t LM B init
  have good : Converges ((goodArm root rev).at t) := by
    cases R : rev
    · simp [R,goodArm,xp_at] at *; exact LM.1.1
    · simp [R,goodArm,yp_at] at *; exact LM.1.1
  exact fail good

def row0 : Row := ⟨⟨766959670222,2507653251072⟩,false,⟨20707911096014,67706637778944⟩,⟨1092018749204,3570467226624⟩,⟨20707911096014,67706637778944⟩,[.physical ⟨14543827820519,47552535724032⟩ 0 9,
  .edge ⟨.lift ⟨4847942606839,15850845241344⟩,⟨130894450384673,427972821516288⟩⟩,
  .physical ⟨98170837788505,320979616137216⟩ 2 0,
  .physical ⟨1092018749204,3570467226624⟩ 16 0],[],[]⟩
theorem ok0 : valid row0=true := by decide +kernel
theorem exclude0 (t : Nat) : ¬WMin (row0.root.at t) row0.rev := exclude row0 ok0 t

def row1 : Row := ⟨⟨1809735796009,2507653251072⟩,false,⟨48862866492263,67706637778944⟩,⟨3389427444195,4696546738176⟩,⟨48862866492263,67706637778944⟩,[.physical ⟨43433659104233,60183678025728⟩ 0 3,
  .edge ⟨.lift ⟨14477886368077,20061226008576⟩,⟨390902931938099,541653102231552⟩⟩,
  .physical ⟨30921032702135,42845606719488⟩ 10 0,
  .physical ⟨781805863876184,1083306204463104⟩ 0 11,
  .physical ⟨45757270496639,63403380965376⟩ 0 7,
  .edge ⟨.drop ⟨1694713722097,2348273369088⟩,⟨5084141166293,7044820107264⟩⟩,
  .physical ⟨3389427444195,4696546738176⟩ 0 1],[],[]⟩
theorem ok1 : valid row1=true := by decide +kernel
theorem exclude1 (t : Nat) : ¬WMin (row1.root.at t) row1.rev := exclude row1 ok1 t

def root2 : Prog := ⟨674921373023,2507653251072⟩
def path2 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨1216230229361,4518872583696⟩ 15 0,
  .physical ⟨18222877071641,67706637778944⟩ 0 15]
theorem ok2 : ShadowOrientedRegion42VetoFrontierRows.pathOK (price root2 true) true (badArm root2 true) (goodArm root2 true) path2=true := by decide +kernel
theorem exclude2 (t : Nat) : ¬WMin (root2.at t) true := excludeOriginal root2 true path2 (by decide +kernel) ok2 t

def root3 : Prog := ⟨2334134123533,2507653251072⟩
def path3 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨2804123654390,3012581722464⟩ 14 0,
  .physical ⟨63021621335411,67706637778944⟩ 0 14]
theorem ok3 : ShadowOrientedRegion42VetoFrontierRows.pathOK (price root3 true) true (badArm root3 true) (goodArm root3 true) path3=true := by decide +kernel
theorem exclude3 (t : Nat) : ¬WMin (root3.at t) true := excludeOriginal root3 true path3 (by decide +kernel) ok3 t

def row4 : Row := ⟨⟨2457564122999,2507653251072⟩,true,⟨7372692368999,7522959753216⟩,⟨492067816498,502096953744⟩,⟨7372692368999,7522959753216⟩,[.physical ⟨18662127559031,19042491875328⟩ 5 0,
  .physical ⟨3883558120295,3962711310336⟩ 0 12,
  .edge ⟨.lift ⟨1294519373431,1320903770112⟩,⟨34952023082657,35664401793024⟩⟩,
  .physical ⟨44236154213990,45137758519296⟩ 6 0,
  .physical ⟨492067816498,502096953744⟩ 16 0],[],[]⟩
theorem ok4 : valid row4=true := by decide +kernel
theorem exclude4 (t : Nat) : ¬WMin (row4.root.at t) row4.rev := exclude row4 ok4 t

def row5 : Row := ⟨⟨1674744390289,2507653251072⟩,false,⟨45218098537823,67706637778944⟩,⟨3395186742859,5083731656658⟩,⟨45218098537823,67706637778944⟩,[.physical ⟨228916623847733,342764853755904⟩ 4 0,
  .physical ⟨5092780114289,7625597484987⟩ 15 0,
  .physical ⟨457833247695472,685529707511808⟩ 0 16,
  .physical ⟨3395186742859,5083731656658⟩ 15 0],[],[]⟩
theorem ok5 : valid row5=true := by decide +kernel
theorem exclude5 (t : Nat) : ¬WMin (row5.root.at t) row5.rev := exclude row5 ok5 t

def row6 : Row := ⟨⟨2410850073139,2507653251072⟩,true,⟨7232550219419,7522959753216⟩,⟨254269343651,264479053824⟩,⟨7232550219419,7522959753216⟩,[.physical ⟨12204928495271,12694994583552⟩ 4 0,
  .physical ⟨5714607580775,5944066965504⟩ 0 10,
  .edge ⟨.lift ⟨1904869193591,1981355655168⟩,⟨51431468226977,53496602689536⟩⟩,
  .physical ⟨65092951974770,67706637778944⟩ 6 0,
  .physical ⟨2172215056898,2259436291848⟩ 16 0,
  .physical ⟨2288424092861,2380311484416⟩ 0 8,
  .edge ⟨.drop ⟨84756447883,88159684608⟩,⟨254269343651,264479053824⟩⟩],[],[]⟩
theorem ok6 : valid row6=true := by decide +kernel
theorem exclude6 (t : Nat) : ¬WMin (row6.root.at t) row6.rev := exclude row6 ok6 t

def row7 : Row := ⟨⟨2163752405037,2507653251072⟩,true,⟨6491257215113,7522959753216⟩,⟨487394011555,564859072962⟩,⟨6491257215113,7522959753216⟩,[.physical ⟨7302664367003,8463329722368⟩ 3 0,
  .physical ⟨731091017333,847288609443⟩ 16 0,
  .physical ⟨32861989651501,38084983750656⟩ 0 15,
  .physical ⟨487394011555,564859072962⟩ 14 0],[],[]⟩
theorem ok7 : valid row7=true := by decide +kernel
theorem exclude7 (t : Nat) : ¬WMin (row7.root.at t) row7.rev := exclude row7 ok7 t

def row8 : Row := ⟨⟨1238923679263,2507653251072⟩,true,⟨3716771037791,7522959753216⟩,⟨196001597696,396718580736⟩,⟨3716771037791,7522959753216⟩,[.physical ⟨7056057517058,14281868906496⟩ 7 0,
  .physical ⟨2477847358526,5015306502144⟩ 0 8,
  .edge ⟨.lift ⟨825949119508,1671768834048⟩,⟨22300626226736,45137758519296⟩⟩,
  .physical ⟨196001597696,396718580736⟩ 10 0],[],[]⟩
theorem ok8 : valid row8=true := by decide +kernel
theorem exclude8 (t : Nat) : ¬WMin (row8.root.at t) row8.rev := exclude row8 ok8 t

def row9 : Row := ⟨⟨1973589180826,2507653251072⟩,false,⟨53286907882322,67706637778944⟩,⟨4001030761138,5083731656658⟩,⟨53286907882322,67706637778944⟩,[.physical ⟨47366140339841,60183678025728⟩ 0 3,
  .edge ⟨.lift ⟨15788713446613,20061226008576⟩,⟨426295263058571,541653102231552⟩⟩,
  .physical ⟨101161864182845,128536820158464⟩ 10 0,
  .physical ⟨119895542735222,152339935002624⟩ 0 5,
  .physical ⟨4001030761138,5083731656658⟩ 16 0],[],[]⟩
theorem ok9 : valid row9=true := by decide +kernel
theorem exclude9 (t : Nat) : ¬WMin (row9.root.at t) row9.rev := exclude row9 ok9 t

def row10 : Row := ⟨⟨1541011555396,2507653251072⟩,true,⟨4623034666190,7522959753216⟩,⟨347119107569,564859072962⟩,⟨4623034666190,7522959753216⟩,[.physical ⟨4936805085431,8033551259904⟩ 11 0,
  .physical ⟨4388271187049,7140934453248⟩ 0 3,
  .edge ⟨.lift ⟨1462757062349,2380311484416⟩,⟨39494440683443,64268410079232⟩⟩,
  .physical ⟨520678661354,847288609443⟩ 11 0,
  .physical ⟨17553084748177,28563737812992⟩ 0 13,
  .physical ⟨347119107569,564859072962⟩ 12 0],[],[]⟩
theorem ok10 : valid row10=true := by decide +kernel
theorem exclude10 (t : Nat) : ¬WMin (row10.root.at t) row10.rev := exclude row10 ok10 t

def root11 : Prog := ⟨61797926527,2507653251072⟩
def path11 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨625704006095,25389989167104⟩ 3 0,
  .physical ⟨125282104004,5083731656658⟩ 15 0,
  .physical ⟨2111751020567,85691213438976⟩ 0 12,
  .physical ⟨1668544016249,67706637778944⟩ 0 6]
theorem ok11 : ShadowOrientedRegion42VetoFrontierRows.pathOK (price root11 true) true (badArm root11 true) (goodArm root11 true) path11=true := by decide +kernel
theorem exclude11 (t : Nat) : ¬WMin (root11.at t) true := excludeOriginal root11 true path11 (by decide +kernel) ok11 t

def row12 : Row := ⟨⟨933872523230,2507653251072⟩,false,⟨25214558127230,67706637778944⟩,⟨1867745046461,5015306502144⟩,⟨25214558127230,67706637778944⟩,[.physical ⟨35901197021000,96402615118848⟩ 9 0,
  .physical ⟨14183188946567,38084983750656⟩ 0 5,
  .edge ⟨.lift ⟨4727729648855,12694994583552⟩,⟨127648700519105,342764853755904⟩⟩,
  .physical ⟨10097211662156,27113235502176⟩ 10 0,
  .physical ⟨16809705418151,45137758519296⟩ 0 15,
  .edge ⟨.drop ⟨622581682153,1671768834048⟩,⟨1867745046461,5015306502144⟩⟩],[],[]⟩
theorem ok12 : valid row12=true := by decide +kernel
theorem exclude12 (t : Nat) : ¬WMin (row12.root.at t) row12.rev := exclude row12 ok12 t

def row13 : Row := ⟨⟨2186426704105,2507653251072⟩,false,⟨59033521010855,67706637778944⟩,⟨3940011915611,4518872583696⟩,⟨59033521010855,67706637778944⟩,[.physical ⟨52474240898537,60183678025728⟩ 0 3,
  .edge ⟨.lift ⟨17491413632845,20061226008576⟩,⟨472268168086835,541653102231552⟩⟩,
  .physical ⟨1062603378195380,1218719480020992⟩ 2 0,
  .physical ⟨3940011915611,4518872583696⟩ 16 0],[],[]⟩
theorem ok13 : valid row13=true := by decide +kernel
theorem exclude13 (t : Nat) : ¬WMin (row13.root.at t) row13.rev := exclude row13 ok13 t

def row14 : Row := ⟨⟨708306405109,2507653251072⟩,true,⟨2124919215329,7522959753216⟩,⟨159548892652,564859072962⟩,⟨2124919215329,7522959753216⟩,[.physical ⟨2390534117246,8463329722368⟩ 3 0,
  .physical ⟨1678948515815,5944066965504⟩ 0 9,
  .edge ⟨.lift ⟨559649505271,1981355655168⟩,⟨15110536642337,53496602689536⟩⟩,
  .physical ⟨1344675440951,4760622968832⟩ 13 0,
  .edge ⟨.lift ⟨448225146983,1586874322944⟩,⟨12102078968561,42845606719488⟩⟩,
  .physical ⟨159548892652,564859072962⟩ 11 0],[],[]⟩
theorem ok14 : valid row14=true := by decide +kernel
theorem exclude14 (t : Nat) : ¬WMin (row14.root.at t) row14.rev := exclude row14 ok14 t
end ShadowOrientedRegion42SaturationRowsV2
