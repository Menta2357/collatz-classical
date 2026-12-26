import ShadowOrientedRegion81Over2GuardSplitRows
namespace ShadowOrientedRegion81Over2ExactGuardRows
open Phase85Unweighted ShadowOrientedPrice43NarrowDual
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def root0 : Prog := ⟨1014823258357,10030613004288⟩
def target0 : Prog := ⟨257167190192,2541865828329⟩
def path0 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨1828744463587,18075490334784⟩ 15 0,
  .physical ⟨1828744463586,18075490334784⟩ 4 4,
  .physical ⟨914372231793,9037745167392⟩ 1 0,
  .physical ⟨685779173845,6778308875544⟩ 2 0,
  .physical ⟨514334380384,5083731656658⟩ 2 0,
  .physical ⟨257167190192,2541865828329⟩ 1 0]
theorem exclude0 (t : Nat) : ¬WMin (root0.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root0 target0 true path0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root1 : Prog := ⟨6030129760501,10030613004288⟩
def target1 : Prog := ⟨1528100104357,2541865828329⟩
def path1 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨16299734446469,27113235502176⟩ 16 0,
  .edge ⟨.drop ⟨603693868387,1004193907488⟩,⟨1811081605163,3012581722464⟩⟩,
  .physical ⟨45791297868811,76169967501312⟩ 0 11,
  .physical ⟨2037466805809,3389154437772⟩ 14 0,
  .physical ⟨1528100104357,2541865828329⟩ 2 0]
theorem exclude1 (t : Nat) : ¬WMin (root1.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root1 target1 true path1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root2 : Prog := ⟨608064737407,20061226008576⟩
def target2 : Prog := ⟨1386811632640,45753584909922⟩
def path2 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨14593553697785,481469424205824⟩ 0 3,
  .edge ⟨.lift ⟨4864517899261,160489808068608⟩,⟨131341983280067,4333224817852416⟩⟩,
  .physical ⟨295519462380152,9749755840167936⟩ 2 0,
  .physical ⟨3287257203295,108452942008704⟩ 16 0,
  .physical ⟨11094493061123,366028679279376⟩ 3 0,
  .physical ⟨16641739591685,549043018919064⟩ 1 0,
  .physical ⟨24962609387528,823564528378596⟩ 1 0,
  .physical ⟨12481304693764,411782264189298⟩ 1 0,
  .physical ⟨6240652346882,205891132094649⟩ 1 0,
  .edge ⟨.drop ⟨231135272106,7625597484987⟩,⟨693405816320,22876792454961⟩⟩,
  .physical ⟨1386811632640,45753584909922⟩ 0 1,
  .physical ⟨2773623265280,91507169819844⟩ 0 1,
  .physical ⟨1386811632640,45753584909922⟩ 1 0]
theorem exclude2 (t : Nat) : ¬WMin (root2.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root2 target2 false path2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root3 : Prog := ⟨3115717988479,40122452017152⟩
def target3 : Prog := ⟨6316453107893,81339706506528⟩
def path3 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨74777231723513,962938848411648⟩ 0 3,
  .edge ⟨.lift ⟨24925743907837,320979616137216⟩,⟨672995085511619,8666449635704832⟩⟩,
  .physical ⟨1009492628267429,12999674453557248⟩ 1 0,
  .physical ⟨33687749908766,433811768034816⟩ 16 0,
  .edge ⟨.lift ⟨11229249969588,144603922678272⟩,⟨303189749178896,3904305912313344⟩⟩,
  .physical ⟨718671998053676,9254651051409408⟩ 0 6,
  .physical ⟨12632906215787,162679413013056⟩ 11 2,
  .physical ⟨21318029239142,274521509459532⟩ 4 0,
  .edge ⟨.drop ⟨789556638486,10167463313316⟩,⟨2368669915460,30502389939948⟩⟩,
  .physical ⟨12632906215786,162679413013056⟩ 0 4,
  .physical ⟨6316453107893,81339706506528⟩ 1 0]
theorem exclude3 (t : Nat) : ¬WMin (root3.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root3 target3 false path3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root4 : Prog := ⟨5623371239551,40122452017152⟩
def target4 : Prog := ⟨11400184764551,81339706506528⟩
def path4 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨134960909749241,962938848411648⟩ 0 3,
  .edge ⟨.lift ⟨44986969916413,320979616137216⟩,⟨1214648187743171,8666449635704832⟩⟩,
  .physical ⟨1821972281614757,12999674453557248⟩ 1 0,
  .physical ⟨60800985410942,433811768034816⟩ 16 0,
  .edge ⟨.lift ⟨20266995136980,144603922678272⟩,⟨547208868698480,3904305912313344⟩⟩,
  .physical ⟨1297087688766764,9254651051409408⟩ 0 6,
  .physical ⟨22800369529103,162679413013056⟩ 11 2,
  .physical ⟨22800369529102,162679413013056⟩ 6 6,
  .physical ⟨11400184764551,81339706506528⟩ 1 0]
theorem exclude4 (t : Nat) : ¬WMin (root4.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root4 target4 false path4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root5 : Prog := ⟨8131024490623,40122452017152⟩
def target5 : Prog := ⟨16483916421209,81339706506528⟩
def path5 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨195144587774969,962938848411648⟩ 0 3,
  .edge ⟨.lift ⟨65048195924989,320979616137216⟩,⟨1756301289974723,8666449635704832⟩⟩,
  .physical ⟨2634451934962085,12999674453557248⟩ 1 0,
  .physical ⟨87914220913118,433811768034816⟩ 16 0,
  .edge ⟨.lift ⟨29304740304372,144603922678272⟩,⟨791227988218064,3904305912313344⟩⟩,
  .physical ⟨1875503379479852,9254651051409408⟩ 0 6,
  .physical ⟨32967832842419,162679413013056⟩ 11 2,
  .physical ⟨32967832842418,162679413013056⟩ 4 4,
  .physical ⟨16483916421209,81339706506528⟩ 1 0]
theorem exclude5 (t : Nat) : ¬WMin (root5.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root5 target5 false path5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root6 : Prog := ⟨10638677741695,40122452017152⟩
def target6 : Prog := ⟨21567648077867,81339706506528⟩
def path6 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨255328265800697,962938848411648⟩ 0 3,
  .edge ⟨.lift ⟨85109421933565,320979616137216⟩,⟨2297954392206275,8666449635704832⟩⟩,
  .physical ⟨3446931588309413,12999674453557248⟩ 1 0,
  .physical ⟨115027456415294,433811768034816⟩ 16 0,
  .edge ⟨.lift ⟨38342485471764,144603922678272⟩,⟨1035247107737648,3904305912313344⟩⟩,
  .physical ⟨2453919070192940,9254651051409408⟩ 0 6,
  .physical ⟨43135296155735,162679413013056⟩ 11 2,
  .physical ⟨43135296155734,162679413013056⟩ 5 5,
  .physical ⟨21567648077867,81339706506528⟩ 1 0]
theorem exclude6 (t : Nat) : ¬WMin (root6.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root6 target6 false path6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root7 : Prog := ⟨13146330992767,40122452017152⟩
def target7 : Prog := ⟨26651379734525,81339706506528⟩
def path7 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨315511943826425,962938848411648⟩ 0 3,
  .edge ⟨.lift ⟨105170647942141,320979616137216⟩,⟨2839607494437827,8666449635704832⟩⟩,
  .physical ⟨4259411241656741,12999674453557248⟩ 1 0,
  .physical ⟨142140691917470,433811768034816⟩ 16 0,
  .edge ⟨.lift ⟨47380230639156,144603922678272⟩,⟨1279266227257232,3904305912313344⟩⟩,
  .physical ⟨3032334760906028,9254651051409408⟩ 0 6,
  .physical ⟨53302759469051,162679413013056⟩ 11 2,
  .physical ⟨89948406604025,274521509459532⟩ 4 0,
  .edge ⟨.drop ⟨3331422466815,10167463313316⟩,⟨9994267400447,30502389939948⟩⟩,
  .physical ⟨53302759469050,162679413013056⟩ 0 4,
  .physical ⟨26651379734525,81339706506528⟩ 1 0]
theorem exclude7 (t : Nat) : ¬WMin (root7.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root7 target7 false path7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root8 : Prog := ⟨18161637494911,40122452017152⟩
def target8 : Prog := ⟨36818843047841,81339706506528⟩
def path8 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨435879299877881,962938848411648⟩ 0 3,
  .edge ⟨.lift ⟨145293099959293,320979616137216⟩,⟨3922913698900931,8666449635704832⟩⟩,
  .physical ⟨5884370548351397,12999674453557248⟩ 1 0,
  .physical ⟨196367162921822,433811768034816⟩ 16 0,
  .edge ⟨.lift ⟨65455720973940,144603922678272⟩,⟨1767304466296400,3904305912313344⟩⟩,
  .physical ⟨4189166142332204,9254651051409408⟩ 0 6,
  .physical ⟨73637686095683,162679413013056⟩ 11 2,
  .physical ⟨73637686095682,162679413013056⟩ 4 4,
  .physical ⟨36818843047841,81339706506528⟩ 1 0]
theorem exclude8 (t : Nat) : ¬WMin (root8.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root8 target8 false path8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root9 : Prog := ⟨23176943997055,40122452017152⟩
def target9 : Prog := ⟨46986306361157,81339706506528⟩
def path9 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨556246655929337,962938848411648⟩ 0 3,
  .edge ⟨.lift ⟨185415551976445,320979616137216⟩,⟨5006219903364035,8666449635704832⟩⟩,
  .physical ⟨7509329855046053,12999674453557248⟩ 1 0,
  .physical ⟨250593633926174,433811768034816⟩ 16 0,
  .edge ⟨.lift ⟨83531211308724,144603922678272⟩,⟨2255342705335568,3904305912313344⟩⟩,
  .physical ⟨5345997523758380,9254651051409408⟩ 0 6,
  .physical ⟨93972612722315,162679413013056⟩ 11 2,
  .physical ⟨158578783968908,274521509459532⟩ 4 0,
  .edge ⟨.drop ⟨5873288295144,10167463313316⟩,⟨17619864885434,30502389939948⟩⟩,
  .physical ⟨93972612722314,162679413013056⟩ 0 4,
  .physical ⟨46986306361157,81339706506528⟩ 1 0]
theorem exclude9 (t : Nat) : ¬WMin (root9.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root9 target9 false path9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root10 : Prog := ⟨25684597248127,40122452017152⟩
def target10 : Prog := ⟨52070038017815,81339706506528⟩
def path10 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨616430333955065,962938848411648⟩ 0 3,
  .edge ⟨.lift ⟨205476777985021,320979616137216⟩,⟨5547873005595587,8666449635704832⟩⟩,
  .physical ⟨8321809508393381,12999674453557248⟩ 1 0,
  .physical ⟨277706869428350,433811768034816⟩ 16 0,
  .edge ⟨.lift ⟨92568956476116,144603922678272⟩,⟨2499361824855152,3904305912313344⟩⟩,
  .physical ⟨5924413214471468,9254651051409408⟩ 0 6,
  .physical ⟨104140076035631,162679413013056⟩ 11 2,
  .physical ⟨395406851197790,617673396283947⟩ 6 0,
  .edge ⟨.drop ⟨14644698192510,22876792454961⟩,⟨43934094577532,68630377364883⟩⟩,
  .physical ⟨104140076035630,162679413013056⟩ 0 6,
  .physical ⟨52070038017815,81339706506528⟩ 1 0]
theorem exclude10 (t : Nat) : ¬WMin (root10.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root10 target10 false path10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root11 : Prog := ⟨28192250499199,40122452017152⟩
def target11 : Prog := ⟨57153769674473,81339706506528⟩
def path11 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨676614011980793,962938848411648⟩ 0 3,
  .edge ⟨.lift ⟨225538003993597,320979616137216⟩,⟨6089526107827139,8666449635704832⟩⟩,
  .physical ⟨9134289161740709,12999674453557248⟩ 1 0,
  .physical ⟨304820104930526,433811768034816⟩ 16 0,
  .edge ⟨.lift ⟨101606701643508,144603922678272⟩,⟨2743380944374736,3904305912313344⟩⟩,
  .physical ⟨6502828905184556,9254651051409408⟩ 0 6,
  .physical ⟨114307539348947,162679413013056⟩ 11 2,
  .physical ⟨114307539348946,162679413013056⟩ 4 4,
  .physical ⟨57153769674473,81339706506528⟩ 1 0]
theorem exclude11 (t : Nat) : ¬WMin (root11.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root11 target11 false path11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root12 : Prog := ⟨30699903750271,40122452017152⟩
def target12 : Prog := ⟨62237501331131,81339706506528⟩
def path12 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨736797690006521,962938848411648⟩ 0 3,
  .edge ⟨.lift ⟨245599230002173,320979616137216⟩,⟨6631179210058691,8666449635704832⟩⟩,
  .physical ⟨9946768815088037,12999674453557248⟩ 1 0,
  .physical ⟨331933340432702,433811768034816⟩ 16 0,
  .edge ⟨.lift ⟨110644446810900,144603922678272⟩,⟨2987400063894320,3904305912313344⟩⟩,
  .physical ⟨7081244595897644,9254651051409408⟩ 0 6,
  .physical ⟨124475002662263,162679413013056⟩ 11 2,
  .physical ⟨124475002662262,162679413013056⟩ 5 5,
  .physical ⟨62237501331131,81339706506528⟩ 1 0]
theorem exclude12 (t : Nat) : ¬WMin (root12.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root12 target12 false path12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root13 : Prog := ⟨33207557001343,40122452017152⟩
def target13 : Prog := ⟨67321232987789,81339706506528⟩
def path13 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨796981368032249,962938848411648⟩ 0 3,
  .edge ⟨.lift ⟨265660456010749,320979616137216⟩,⟨7172832312290243,8666449635704832⟩⟩,
  .physical ⟨10759248468435365,12999674453557248⟩ 1 0,
  .physical ⟨359046575934878,433811768034816⟩ 16 0,
  .edge ⟨.lift ⟨119682191978292,144603922678272⟩,⟨3231419183413904,3904305912313344⟩⟩,
  .physical ⟨7659660286610732,9254651051409408⟩ 0 6,
  .physical ⟨134642465975579,162679413013056⟩ 11 2,
  .physical ⟨227209161333791,274521509459532⟩ 4 0,
  .edge ⟨.drop ⟨8415154123473,10167463313316⟩,⟨25245462370421,30502389939948⟩⟩,
  .physical ⟨134642465975578,162679413013056⟩ 0 4,
  .physical ⟨67321232987789,81339706506528⟩ 1 0]
theorem exclude13 (t : Nat) : ¬WMin (root13.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root13 target13 false path13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root14 : Prog := ⟨38222863503487,40122452017152⟩
def target14 : Prog := ⟨77488696301105,81339706506528⟩
def path14 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨917348724083705,962938848411648⟩ 0 3,
  .edge ⟨.lift ⟨305782908027901,320979616137216⟩,⟨8256138516753347,8666449635704832⟩⟩,
  .physical ⟨12384207775130021,12999674453557248⟩ 1 0,
  .physical ⟨413273046939230,433811768034816⟩ 16 0,
  .edge ⟨.lift ⟨137757682313076,144603922678272⟩,⟨3719457422453072,3904305912313344⟩⟩,
  .physical ⟨8816491668036908,9254651051409408⟩ 0 6,
  .physical ⟨154977392602211,162679413013056⟩ 11 2,
  .physical ⟨154977392602210,162679413013056⟩ 4 4,
  .physical ⟨77488696301105,81339706506528⟩ 1 0]
theorem exclude14 (t : Nat) : ¬WMin (root14.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root14 target14 false path14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root15 : Prog := ⟨15653984243839,80244904034304⟩
def target15 : Prog := ⟨26776500236311,137260754729766⟩
def path15 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨375695621852153,1925877696823296⟩ 0 3,
  .edge ⟨.lift ⟨125231873950717,641959232274432⟩,⟨3381260596669379,17332899271409664⟩⟩,
  .physical ⟨5071890895004069,25999348907114496⟩ 1 0,
  .physical ⟨169253927419646,867623536069632⟩ 16 0,
  .edge ⟨.lift ⟨56417975806548,289207845356544⟩,⟨1523285346776816,7808611824626688⟩⟩,
  .physical ⟨3610750451619116,18509302102818816⟩ 0 6,
  .physical ⟨63470222782367,325358826026112⟩ 11 2,
  .physical ⟨214212001890491,1098086037838128⟩ 3 0,
  .physical ⟨321318002835737,1647129056757192⟩ 1 0,
  .physical ⟨481977004253606,2470693585135788⟩ 1 0,
  .physical ⟨240988502126803,1235346792567894⟩ 1 0,
  .physical ⟨361482753190205,1853020188851841⟩ 1 0,
  .edge ⟨.drop ⟨13388250118155,68630377364883⟩,⟨40164750354467,205891132094649⟩⟩,
  .physical ⟨26776500236311,137260754729766⟩ 0 1,
  .physical ⟨53553000472622,274521509459532⟩ 0 1,
  .physical ⟨26776500236311,137260754729766⟩ 1 0]
theorem exclude15 (t : Nat) : ¬WMin (root15.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root15 target15 false path15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root16 : Prog := ⟨55776436260991,80244904034304⟩
def target16 : Prog := ⟨95406877601194,137260754729766⟩
def path16 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨1338634470263801,1925877696823296⟩ 0 3,
  .edge ⟨.lift ⟨446211490087933,641959232274432⟩,⟨12047710232374211,17332899271409664⟩⟩,
  .physical ⟨18071565348561317,25999348907114496⟩ 1 0,
  .physical ⟨603065695454462,867623536069632⟩ 16 0,
  .edge ⟨.lift ⟨201021898484820,289207845356544⟩,⟨5427591259090160,7808611824626688⟩⟩,
  .physical ⟨12865401503028524,18509302102818816⟩ 0 6,
  .physical ⟨226149635795423,325358826026112⟩ 11 2,
  .physical ⟨763255020809555,1098086037838128⟩ 3 0,
  .physical ⟨1144882531214333,1647129056757192⟩ 1 0,
  .physical ⟨1717323796821500,2470693585135788⟩ 1 0,
  .physical ⟨858661898410750,1235346792567894⟩ 1 0,
  .physical ⟨429330949205375,617673396283947⟩ 1 0,
  .edge ⟨.drop ⟨15901146266865,22876792454961⟩,⟨47703438800597,68630377364883⟩⟩,
  .physical ⟨95406877601194,137260754729766⟩ 0 1,
  .physical ⟨190813755202388,274521509459532⟩ 0 1,
  .physical ⟨95406877601194,137260754729766⟩ 1 0]
theorem exclude16 (t : Nat) : ¬WMin (root16.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root16 target16 false path16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root17 : Prog := ⟨115960114286719,160489808068608⟩
def target17 : Prog := ⟨297528665472778,411782264189298⟩
def path17 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨2783042742881273,3851755393646592⟩ 0 3,
  .edge ⟨.lift ⟨927680914293757,1283918464548864⟩,⟨25047384685931459,34665798542819328⟩⟩,
  .physical ⟨37571077028897189,51998697814228992⟩ 1 0,
  .physical ⟨1253783347506686,1735247072139264⟩ 16 0,
  .edge ⟨.lift ⟨417927782502228,578415690713088⟩,⟨11284050127560176,15617223649253376⟩⟩,
  .physical ⟨26747378080142636,37018604205637632⟩ 0 6,
  .physical ⟨470168755315007,650717652052224⟩ 11 2,
  .physical ⟨1586819549188151,2196172075676256⟩ 3 0,
  .physical ⟨2380229323782227,3294258113514384⟩ 1 0,
  .physical ⟨3570343985673341,4941387170271576⟩ 1 0,
  .physical ⟨5355515978510012,7412080755407364⟩ 1 0,
  .physical ⟨2677757989255006,3706040377703682⟩ 1 0,
  .physical ⟨1338878994627503,1853020188851841⟩ 1 0,
  .edge ⟨.drop ⟨49588110912129,68630377364883⟩,⟨148764332736389,205891132094649⟩⟩,
  .physical ⟨297528665472778,411782264189298⟩ 0 1,
  .physical ⟨595057330945556,823564528378596⟩ 0 1,
  .physical ⟨396704887297037,549043018919064⟩ 0 1,
  .physical ⟨297528665472778,411782264189298⟩ 2 0]
theorem exclude17 (t : Nat) : ¬WMin (root17.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root17 target17 false path17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root18 : Prog := ⟨156082566303871,320979616137216⟩
def target18 : Prog := ⟨300355673640077,617673396283947⟩
def path18 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨3745981591292921,7703510787293184⟩ 0 3,
  .edge ⟨.lift ⟨1248660530430973,2567836929097728⟩,⟨33713834321636291,69331597085638656⟩⟩,
  .physical ⟨50570751482454437,103997395628457984⟩ 1 0,
  .physical ⟨1687595115541502,3470494144278528⟩ 16 0,
  .edge ⟨.lift ⟨562531705180500,1156831381426176⟩,⟨15188356039873520,31234447298506752⟩⟩,
  .physical ⟨85338143126641882,175495605123022848⟩ 0 12,
  .physical ⟨949272252492095,1952152956156672⟩ 16 0,
  .physical ⟨3203793852160823,6588516227028768⟩ 3 0,
  .physical ⟨4805690778241235,9882774340543152⟩ 1 0,
  .physical ⟨7208536167361853,14824161510814728⟩ 1 0,
  .physical ⟨10812804251042780,22236242266222092⟩ 1 0,
  .physical ⟨5406402125521390,11118121133111046⟩ 1 0,
  .physical ⟨2703201062760695,5559060566555523⟩ 1 0,
  .edge ⟨.drop ⟨100118557880025,205891132094649⟩,⟨300355673640077,617673396283947⟩⟩,
  .physical ⟨600711347280154,1235346792567894⟩ 0 1,
  .physical ⟨1201422694560308,2470693585135788⟩ 0 1,
  .physical ⟨800948463040205,1647129056757192⟩ 0 1,
  .physical ⟨600711347280154,1235346792567894⟩ 2 0,
  .physical ⟨300355673640077,617673396283947⟩ 1 0]
theorem exclude18 (t : Nat) : ¬WMin (root18.at t) false := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root18 target18 false path18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root19 : Prog := ⟨2316368844109,40122452017152⟩
def target19 : Prog := ⟨521771483901,9037745167392⟩
def path19 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨10423659798494,180551034077184⟩ 1 0,
  .physical ⟨1043542967803,18075490334784⟩ 16 0,
  .physical ⟨1760978758169,30502389939948⟩ 4 0,
  .edge ⟨.drop ⟨65221435487,1129718145924⟩,⟨195664306463,3389154437772⟩⟩,
  .physical ⟨1043542967802,18075490334784⟩ 0 4,
  .physical ⟨521771483901,9037745167392⟩ 1 0]
theorem exclude19 (t : Nat) : ¬WMin (root19.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root19 target19 true path19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root20 : Prog := ⟨7331675346253,40122452017152⟩
def target20 : Prog := ⟨1651489629825,9037745167392⟩
def path20 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨32992539058142,180551034077184⟩ 1 0,
  .physical ⟨3302979259651,18075490334784⟩ 16 0,
  .physical ⟨3302979259650,18075490334784⟩ 4 4,
  .physical ⟨1651489629825,9037745167392⟩ 1 0]
theorem exclude20 (t : Nat) : ¬WMin (root20.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root20 target20 true path20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root21 : Prog := ⟨9839328597325,40122452017152⟩
def target21 : Prog := ⟨2216348702787,9037745167392⟩
def path21 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨44276978687966,180551034077184⟩ 1 0,
  .physical ⟨4432697405575,18075490334784⟩ 16 0,
  .physical ⟨11220265307864,45753584909922⟩ 5 0,
  .edge ⟨.drop ⟨415565381772,1694577218886⟩,⟨1246696145318,5083731656658⟩⟩,
  .physical ⟨4432697405574,18075490334784⟩ 0 5,
  .physical ⟨2216348702787,9037745167392⟩ 1 0]
theorem exclude21 (t : Nat) : ¬WMin (root21.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root21 target21 true path21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root22 : Prog := ⟨12346981848397,40122452017152⟩
def target22 : Prog := ⟨2781207775749,9037745167392⟩
def path22 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨55561418317790,180551034077184⟩ 1 0,
  .physical ⟨5562415551499,18075490334784⟩ 16 0,
  .physical ⟨9386576243156,30502389939948⟩ 4 0,
  .edge ⟨.drop ⟨347650971968,1129718145924⟩,⟨1042952915906,3389154437772⟩⟩,
  .physical ⟨5562415551498,18075490334784⟩ 0 4,
  .physical ⟨2781207775749,9037745167392⟩ 1 0]
theorem exclude22 (t : Nat) : ¬WMin (root22.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root22 target22 true path22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root23 : Prog := ⟨14854635099469,40122452017152⟩
def target23 : Prog := ⟨3346066848711,9037745167392⟩
def path23 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨66845857947614,180551034077184⟩ 1 0,
  .physical ⟨6692133697423,18075490334784⟩ 16 0,
  .physical ⟨6692133697422,18075490334784⟩ 6 6,
  .physical ⟨3346066848711,9037745167392⟩ 1 0]
theorem exclude23 (t : Nat) : ¬WMin (root23.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root23 target23 true path23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root24 : Prog := ⟨17362288350541,40122452017152⟩
def target24 : Prog := ⟨3910925921673,9037745167392⟩
def path24 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨78130297577438,180551034077184⟩ 1 0,
  .physical ⟨7821851843347,18075490334784⟩ 16 0,
  .physical ⟨7821851843346,18075490334784⟩ 4 4,
  .physical ⟨3910925921673,9037745167392⟩ 1 0]
theorem exclude24 (t : Nat) : ¬WMin (root24.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root24 target24 true path24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root25 : Prog := ⟨19869941601613,40122452017152⟩
def target25 : Prog := ⟨4475784994635,9037745167392⟩
def path25 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨89414737207262,180551034077184⟩ 1 0,
  .physical ⟨8951569989271,18075490334784⟩ 16 0,
  .physical ⟨8951569989270,18075490334784⟩ 5 5,
  .physical ⟨4475784994635,9037745167392⟩ 1 0]
theorem exclude25 (t : Nat) : ¬WMin (root25.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root25 target25 true path25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root26 : Prog := ⟨22377594852685,40122452017152⟩
def target26 : Prog := ⟨5040644067597,9037745167392⟩
def path26 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨100699176837086,180551034077184⟩ 1 0,
  .physical ⟨10081288135195,18075490334784⟩ 16 0,
  .physical ⟨17012173728143,30502389939948⟩ 4 0,
  .edge ⟨.drop ⟨630080508449,1129718145924⟩,⟨1890241525349,3389154437772⟩⟩,
  .physical ⟨10081288135194,18075490334784⟩ 0 4,
  .physical ⟨5040644067597,9037745167392⟩ 1 0]
theorem exclude26 (t : Nat) : ¬WMin (root26.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root26 target26 true path26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root27 : Prog := ⟨27392901354829,40122452017152⟩
def target27 : Prog := ⟨6170362213521,9037745167392⟩
def path27 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨123268056096734,180551034077184⟩ 1 0,
  .physical ⟨12340724427043,18075490334784⟩ 16 0,
  .physical ⟨12340724427042,18075490334784⟩ 4 4,
  .physical ⟨6170362213521,9037745167392⟩ 1 0]
theorem exclude27 (t : Nat) : ¬WMin (root27.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root27 target27 true path27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root28 : Prog := ⟨29900554605901,40122452017152⟩
def target28 : Prog := ⟨6735221286483,9037745167392⟩
def path28 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨134552495726558,180551034077184⟩ 1 0,
  .physical ⟨13470442572967,18075490334784⟩ 16 0,
  .physical ⟨34097057762825,45753584909922⟩ 5 0,
  .edge ⟨.drop ⟨1262853991215,1694577218886⟩,⟨3788561973647,5083731656658⟩⟩,
  .physical ⟨13470442572966,18075490334784⟩ 0 5,
  .physical ⟨6735221286483,9037745167392⟩ 1 0]
theorem exclude28 (t : Nat) : ¬WMin (root28.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root28 target28 true path28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root29 : Prog := ⟨32408207856973,40122452017152⟩
def target29 : Prog := ⟨7300080359445,9037745167392⟩
def path29 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨145836935356382,180551034077184⟩ 1 0,
  .physical ⟨14600160718891,18075490334784⟩ 16 0,
  .physical ⟨24637771213130,30502389939948⟩ 4 0,
  .edge ⟨.drop ⟨912510044930,1129718145924⟩,⟨2737530134792,3389154437772⟩⟩,
  .physical ⟨14600160718890,18075490334784⟩ 0 4,
  .physical ⟨7300080359445,9037745167392⟩ 1 0]
theorem exclude29 (t : Nat) : ¬WMin (root29.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root29 target29 true path29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root30 : Prog := ⟨34915861108045,40122452017152⟩
def target30 : Prog := ⟨7864939432407,9037745167392⟩
def path30 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨157121374986206,180551034077184⟩ 1 0,
  .physical ⟨15729878864815,18075490334784⟩ 16 0,
  .physical ⟨59724383814848,68630377364883⟩ 6 0,
  .edge ⟨.drop ⟨2212014215364,2541865828329⟩,⟨6636042646094,7625597484987⟩⟩,
  .physical ⟨15729878864814,18075490334784⟩ 0 6,
  .physical ⟨7864939432407,9037745167392⟩ 1 0]
theorem exclude30 (t : Nat) : ¬WMin (root30.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root30 target30 true path30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root31 : Prog := ⟨37423514359117,40122452017152⟩
def target31 : Prog := ⟨8429798505369,9037745167392⟩
def path31 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨168405814616030,180551034077184⟩ 1 0,
  .physical ⟨16859597010739,18075490334784⟩ 16 0,
  .physical ⟨16859597010738,18075490334784⟩ 4 4,
  .physical ⟨8429798505369,9037745167392⟩ 1 0]
theorem exclude31 (t : Nat) : ¬WMin (root31.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root31 target31 true path31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root32 : Prog := ⟨39931167610189,40122452017152⟩
def target32 : Prog := ⟨8994657578331,9037745167392⟩
def path32 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨179690254245854,180551034077184⟩ 1 0,
  .physical ⟨17989315156663,18075490334784⟩ 16 0,
  .physical ⟨17989315156662,18075490334784⟩ 5 5,
  .physical ⟨8994657578331,9037745167392⟩ 1 0]
theorem exclude32 (t : Nat) : ¬WMin (root32.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root32 target32 true path32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root33 : Prog := ⟨24885248103757,80244904034304⟩
def target33 : Prog := ⟨4729643274847,15251194969974⟩
def path33 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨111983616466910,361102068154368⟩ 1 0,
  .physical ⟨11211006281119,36150980669568⟩ 16 0,
  .physical ⟨37837146198779,122009559759792⟩ 3 0,
  .physical ⟨56755719298169,183014339639688⟩ 1 0,
  .physical ⟨85133578947254,274521509459532⟩ 1 0,
  .physical ⟨42566789473627,137260754729766⟩ 1 0,
  .physical ⟨63850184210441,205891132094649⟩ 1 0,
  .edge ⟨.drop ⟨2364821637423,7625597484987⟩,⟨7094464912271,22876792454961⟩⟩,
  .physical ⟨4729643274847,15251194969974⟩ 0 1,
  .physical ⟨9459286549694,30502389939948⟩ 0 1,
  .physical ⟨4729643274847,15251194969974⟩ 1 0]
theorem exclude33 (t : Nat) : ¬WMin (root33.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root33 target33 true path33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root34 : Prog := ⟨65007700120909,80244904034304⟩
def target34 : Prog := ⟨12355240759834,15251194969974⟩
def path34 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨292534650544094,361102068154368⟩ 1 0,
  .physical ⟨29286496615903,36150980669568⟩ 16 0,
  .physical ⟨98841926078675,122009559759792⟩ 3 0,
  .physical ⟨148262889118013,183014339639688⟩ 1 0,
  .physical ⟨222394333677020,274521509459532⟩ 1 0,
  .physical ⟨111197166838510,137260754729766⟩ 1 0,
  .physical ⟨55598583419255,68630377364883⟩ 1 0,
  .edge ⟨.drop ⟨2059206793305,2541865828329⟩,⟨6177620379917,7625597484987⟩⟩,
  .physical ⟨12355240759834,15251194969974⟩ 0 1,
  .physical ⟨24710481519668,30502389939948⟩ 0 1,
  .physical ⟨12355240759834,15251194969974⟩ 1 0]
theorem exclude34 (t : Nat) : ¬WMin (root34.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root34 target34 true path34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root35 : Prog := ⟨44946474112333,160489808068608⟩
def target35 : Prog := ⟨7593281793191,27113235502176⟩
def path35 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨202259133505502,722204136308736⟩ 1 0,
  .physical ⟨20248751448511,72301961339136⟩ 16 0,
  .physical ⟨30373127172767,108452942008704⟩ 1 0,
  .physical ⟨20248751448511,72301961339136⟩ 0 1,
  .physical ⟨40497502897022,144603922678272⟩ 0 1,
  .edge ⟨.lift ⟨13499167632340,48201307559424⟩,⟨364477526073200,1301435304104448⟩⟩,
  .physical ⟨182238763036600,650717652052224⟩ 1 0,
  .physical ⟨91119381518300,325358826026112⟩ 1 0,
  .physical ⟨45559690759150,162679413013056⟩ 1 0,
  .physical ⟨22779845379575,81339706506528⟩ 1 0,
  .physical ⟨15186563586383,54226471004352⟩ 0 1,
  .physical ⟨15186563586382,54226471004352⟩ 6 6,
  .physical ⟨7593281793191,27113235502176⟩ 1 0]
theorem exclude35 (t : Nat) : ¬WMin (root35.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root35 target35 true path35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root36 : Prog := ⟨125191378146637,160489808068608⟩
def target36 : Prog := ⟨21149899544279,27113235502176⟩
def path36 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨563361201659870,722204136308736⟩ 1 0,
  .physical ⟨56399732118079,72301961339136⟩ 16 0,
  .physical ⟨84599598177119,108452942008704⟩ 1 0,
  .physical ⟨56399732118079,72301961339136⟩ 0 1,
  .physical ⟨112799464236158,144603922678272⟩ 0 1,
  .edge ⟨.lift ⟨37599821412052,48201307559424⟩,⟨1015195178125424,1301435304104448⟩⟩,
  .physical ⟨507597589062712,650717652052224⟩ 1 0,
  .physical ⟨253798794531356,325358826026112⟩ 1 0,
  .physical ⟨126899397265678,162679413013056⟩ 1 0,
  .physical ⟨63449698632839,81339706506528⟩ 1 0,
  .physical ⟨42299799088559,54226471004352⟩ 0 1,
  .physical ⟨160607049664376,205891132094649⟩ 6 0,
  .edge ⟨.drop ⟨5948409246828,7625597484987⟩,⟨17845227740486,22876792454961⟩⟩,
  .physical ⟨42299799088558,54226471004352⟩ 0 6,
  .physical ⟨21149899544279,27113235502176⟩ 1 0]
theorem exclude36 (t : Nat) : ¬WMin (root36.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root36 target36 true path36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root37 : Prog := ⟨4824022095181,320979616137216⟩
def target37 : Prog := ⟨1031450098898,68630377364883⟩
def path37 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨10854049714159,722204136308736⟩ 2 0,
  .physical ⟨3259891670591,216905884017408⟩ 16 0,
  .physical ⟨11002134388247,732057358558752⟩ 3 0,
  .physical ⟨16503201582371,1098086037838128⟩ 1 0,
  .physical ⟨24754802373557,1647129056757192⟩ 1 0,
  .physical ⟨37132203560336,2470693585135788⟩ 1 0,
  .physical ⟨18566101780168,1235346792567894⟩ 1 0,
  .physical ⟨9283050890084,617673396283947⟩ 1 0,
  .edge ⟨.drop ⟨343816699632,22876792454961⟩,⟨1031450098898,68630377364883⟩⟩,
  .physical ⟨2062900197796,137260754729766⟩ 0 1,
  .physical ⟨4125800395592,274521509459532⟩ 0 1,
  .physical ⟨2750533597061,183014339639688⟩ 0 1,
  .physical ⟨2062900197796,137260754729766⟩ 2 0,
  .physical ⟨1031450098898,68630377364883⟩ 1 0]
theorem exclude37 (t : Nat) : ¬WMin (root37.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root37 target37 true path37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

theorem completeParent (t : Nat) : ¬WMin (1014823258357+2507653251072*t) true := by
  by_cases h : t%2=1
  · have H := ShadowOrientedRegion81Over2GuardSplitRows.exclude0 (t/2)
    change ¬WMin (3522476509429+5015306502144*(t/2)) true at H
    have e : 3522476509429+5015306502144*(t/2)=1014823258357+2507653251072*t := by omega
    rwa [e] at H
  · by_cases j : t%4=0
    · have H := exclude0 (t/4)
      change ¬WMin (1014823258357+10030613004288*(t/4)) true at H
      have e : 1014823258357+10030613004288*(t/4)=1014823258357+2507653251072*t := by omega
      rwa [e] at H
    · have H := exclude1 (t/4)
      change ¬WMin (6030129760501+10030613004288*(t/4)) true at H
      have e : 6030129760501+10030613004288*(t/4)=1014823258357+2507653251072*t := by omega
      rwa [e] at H
end ShadowOrientedRegion81Over2ExactGuardRows
