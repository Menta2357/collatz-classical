import CollatzResidualBase0Rank0Corte58Q12

namespace Base0Q12H5H4R0

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (liftAffine)
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def aH7 (j : Nat) := 8778344336076532919985+11953490159763789447168*j
def bH7_1 (j : Nat) := 734009511514908645+999502313552216064*j
def bH7_2 (j : Nat) := 312824166050401604647+425973332494163902464*j
def bH7_3 (j : Nat) := 869937198832484355+1184595334580404224*j
def bH7_4 (j : Nat) := 5344894149626783885895+7278153735662003552256*j
def bH7_5 (j : Nat) := 451484662973373358267+614787626176508399616*j
def aH6 (j : Nat) := 2801599256194638196401+11953490159763789447168*j
def bH6_1 (j : Nat) := 234258354738800613+999502313552216064*j
def bH6_2 (j : Nat) := 99837499803319653415+425973332494163902464*j
def bH6_3 (j : Nat) := 277639531542282243+1184595334580404224*j
def bH6_4 (j : Nat) := 1705817281795782109767+7278153735662003552256*j
def bH6_5 (j : Nat) := 449268749114938498039+1916879996223737561088*j
def bH6_6 (j : Nat) := 8005047215839953247+34154868120917133312*j
def bH6_7 (j : Nat) := 144090849885119158459+614787626176508399616*j
def aH5 (j : Nat) := 5789971796135585558193+5976745079881894723584*j
def bH5_1 (j : Nat) := 3431094397709976627079+3541774862152233910272*j
def bH5_2 (j : Nat) := 371814860641424378679+383808888404050968576*j
def bH5_3 (j : Nat) := 4020134711794824487915+4149816476691431697408*j
def aR14 (j : Nat) := 1307412986224164515505+11953490159763789447168*j
def bR14_1 (j : Nat) := 774763251095801194375+7083549724304467820544*j
def bR14_2 (j : Nat) := 83958194338386152247+767617776808101937152*j
def bR14_3 (j : Nat) := 907772354276250714859+8299632953382863394816*j
def aR78 (j : Nat) := 7284158066106059239089+11953490159763789447168*j
def bR78_1 (j : Nat) := 1728564853577902729537+2836619246897071128576*j
def bR78_2 (j : Nat) := 5613204992909245449885+9211413321697223245824*j

theorem h7_0_0 (j : Nat) :
    Path (X (aH7 j)) 66 (8164870207128425+11118121133111046*j) 28 40741752315340342523
      "OEEEEEOEOEEOEOOOOEOEOEOOEEEEEOEEEOEOOEEOOEOEEOEEEOEOEOEOEOEOEEOOEE" := by
  have book : Path 26335033008229598759957 66 8164870207128425 28 40741752315340342523
      "OEEEEEOEOEEOEOOOOEOEOEOOEEEEEOEEEOEOOEEOOEOEEOEEEOEOEOEOEOEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (aH7 j)=26335033008229598759957+35860470479291368341504*j by
    unfold X aH7; omega]
  exact liftAffine (z:=486) book (by decide) (by decide) j

theorem h7_0_1 (j : Nat) :
    Path (X (bH7_1 j)) 16 (8164870207128425+11118121133111046*j) 5 58109
      "OEOEEEOEEEEEEOEO" := by
  have book : Path 2202028534544725937 16 8164870207128425 5 58109
      "OEOEEEOEEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (bH7_1 j)=2202028534544725937+2998506940656648192*j by
    unfold X bH7_1; omega]
  exact liftAffine (z:=45753584909922) book (by decide) (by decide) j

theorem h7_1_0 (j : Nat) :
    Path (Y (bH7_1 j)) 0 (19818256810902533435+26986562465909833728*j) 0 0
      "" := by
  have book : Path 19818256810902533435 0 19818256810902533435 0 0
      "" := by
    unfold Path
    decide +kernel
  rw [show Y (bH7_1 j)=19818256810902533435+26986562465909833728*j by
    unfold Y bH7_1; omega]
  exact liftAffine (z:=26986562465909833728) book (by decide) (by decide) j

theorem h7_1_1 (j : Nat) :
    Path (X (bH7_2 j)) 23 (19818256810902533435+26986562465909833728*j) 11 17547859
      "OOOEEOEEEOEOEEEOOEEOOEO" := by
  have book : Path 938472498151204813943 23 19818256810902533435 11 17547859
      "OOOEEOEEEOEOEEEOOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (bH7_2 j)=938472498151204813943+1277919997482491707392*j by
    unfold X bH7_2; omega]
  exact liftAffine (z:=152339935002624) book (by decide) (by decide) j

theorem h7_2_0 (j : Nat) :
    Path (Y (bH7_2 j)) 37 (10886493609504566+14824161510814728*j) 11 70865153269
      "OEOEEEOOOEOEEEEEOEEEEEEOEOEEEOEEEEEEO" := by
  have book : Path 8446252483360843325489 37 10886493609504566 11 70865153269
      "OEOEEEOOOEOEEEEEOEEEEEEOEOEEEOEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (bH7_2 j)=8446252483360843325489+11501279977342425366528*j by
    unfold Y bH7_2; omega]
  exact liftAffine (z:=83682825624) book (by decide) (by decide) j

theorem h7_2_1 (j : Nat) :
    Path (X (bH7_3 j)) 19 (10886493609504566+14824161510814728*j) 7 41479
      "OOEOEEOEEEOEOEOEEEE" := by
  have book : Path 2609811596497453067 19 10886493609504566 7 41479
      "OOEOEEOEEEOEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (bH7_3 j)=2609811596497453067+3553786003741212672*j by
    unfold X bH7_3; omega]
  exact liftAffine (z:=6778308875544) book (by decide) (by decide) j

theorem h7_3_0 (j : Nat) :
    Path (Y (bH7_3 j)) 15 (1567655079768657494+2134679257557320832*j) 7 41257
      "OEEEOOEEOOEOEEO" := by
  have book : Path 23488304368477077605 15 1567655079768657494 7 41257
      "OEEEOOEEOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (bH7_3 j)=23488304368477077605+31984074033670914048*j by
    unfold Y bH7_3; omega]
  exact liftAffine (z:=976076478078336) book (by decide) (by decide) j

theorem h7_3_1 (j : Nat) :
    Path (X (bH7_4 j)) 26 (1567655079768657494+2134679257557320832*j) 8 1342409
      "OOOEEEOOEEEOEEEEEEOOEEEEEE" := by
  have book : Path 16034682448880351657687 26 1567655079768657494 8 1342409
      "OOOEEEOOEEEOEEEEEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (bH7_4 j)=16034682448880351657687+21834461206986010656768*j by
    unfold X bH7_4; omega]
  exact liftAffine (z:=325358826026112) book (by decide) (by decide) j

theorem h7_4_0 (j : Nat) :
    Path (Y (bH7_4 j)) 33 (241063710430363167611+328256967394537077627*j) 15 13374818917
      "OEOEEOEOEEOEEOOOOOEOEEEEOEEEEOOEO" := by
  have book : Path 144312142039923164919185 33 241063710430363167611 15 13374818917
      "OEOEEOEOEEOEEOOOOOEOEEEEOEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (bH7_4 j)=144312142039923164919185+196510150862874095910912*j by
    unfold Y bH7_4; omega]
  exact liftAffine (z:=22876792454961) book (by decide) (by decide) j

theorem h7_4_1 (j : Nat) :
    Path (X (bH7_5 j)) 12 (241063710430363167611+328256967394537077627*j) 6 3269
      "OOEEOEEOOOEE" := by
  have book : Path 1354453988920120074803 12 241063710430363167611 6 3269
      "OOEEOEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (bH7_5 j)=1354453988920120074803+1844362878529525198848*j by
    unfold X bH7_5; omega]
  exact liftAffine (z:=450283905890997363) book (by decide) (by decide) j

theorem h7_5_0 (j : Nat) :
    Path (Y (bH7_5 j)) 11 (4339146787746537016988+5908625413101667397286*j) 6 7483
      "OEEOEEOEOOO" := by
  have book : Path 12190085900281080673229 11 4339146787746537016988 6 7483
      "OEEOEEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (bH7_5 j)=12190085900281080673229+16599265906765726789632*j by
    unfold Y bH7_5; omega]
  exact liftAffine (z:=8105110306037952534) book (by decide) (by decide) j

theorem h7_5_1 (j : Nat) :
    Path (Y (aH7 j)) 66 (4339146787746537016988+5908625413101667397286*j) 38 5927484912834604697
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEEEE" := by
  have book : Path 237015297074066388839615 66 4339146787746537016988 38 5927484912834604697
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (aH7 j)=237015297074066388839615+322744234313622315073536*j by
    unfold Y aH7; omega]
  exact liftAffine (z:=4374) book (by decide) (by decide) j

theorem h6_0_0 (j : Nat) :
    Path (X (aH6 j)) 66 (2605809640572902+11118121133111046*j) 28 40741752315340342523
      "OEEEEEOEOEEOEOOOOEOEOEOOEEEEEOEEEOEOOEEOOEOEEOEEEOEOEOEOEOEOEEOOEE" := by
  have book : Path 8404797768583914589205 66 2605809640572902 28 40741752315340342523
      "OEEEEEOEOEEOEOOOOEOEOEOOEEEEEOEEEOEOOEEOOEOEEOEEEOEOEOEOEOEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (aH6 j)=8404797768583914589205+35860470479291368341504*j by
    unfold X aH6; omega]
  exact liftAffine (z:=486) book (by decide) (by decide) j

theorem h6_0_1 (j : Nat) :
    Path (X (bH6_1 j)) 16 (2605809640572902+11118121133111046*j) 5 58109
      "OEOEEEOEEEEEEOEO" := by
  have book : Path 702775064216401841 16 2605809640572902 5 58109
      "OEOEEEOEEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (bH6_1 j)=702775064216401841+2998506940656648192*j by
    unfold X bH6_1; omega]
  exact liftAffine (z:=45753584909922) book (by decide) (by decide) j

theorem h6_1_0 (j : Nat) :
    Path (Y (bH6_1 j)) 0 (6324975577947616571+26986562465909833728*j) 0 0
      "" := by
  have book : Path 6324975577947616571 0 6324975577947616571 0 0
      "" := by
    unfold Path
    decide +kernel
  rw [show Y (bH6_1 j)=6324975577947616571+26986562465909833728*j by
    unfold Y bH6_1; omega]
  exact liftAffine (z:=26986562465909833728) book (by decide) (by decide) j

theorem h6_1_1 (j : Nat) :
    Path (X (bH6_2 j)) 23 (6324975577947616571+26986562465909833728*j) 11 17547859
      "OOOEEOEEEOEOEEEOOEEOOEO" := by
  have book : Path 299512499409958960247 23 6324975577947616571 11 17547859
      "OOOEEOEEEOEOEEEOOEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (bH6_2 j)=299512499409958960247+1277919997482491707392*j by
    unfold X bH6_2; omega]
  exact liftAffine (z:=152339935002624) book (by decide) (by decide) j

theorem h6_2_0 (j : Nat) :
    Path (Y (bH6_2 j)) 37 (3474412854097202+14824161510814728*j) 11 70865153269
      "OEOEEEOOOEOEEEEEOEEEEEEOEOEEEOEEEEEEO" := by
  have book : Path 2695612494689630642225 37 3474412854097202 11 70865153269
      "OEOEEEOOOEOEEEEEOEEEEEEOEOEEEOEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (bH6_2 j)=2695612494689630642225+11501279977342425366528*j by
    unfold Y bH6_2; omega]
  exact liftAffine (z:=83682825624) book (by decide) (by decide) j

theorem h6_2_1 (j : Nat) :
    Path (X (bH6_3 j)) 19 (3474412854097202+14824161510814728*j) 7 41479
      "OOEOEEOEEEOEOEOEEEE" := by
  have book : Path 832918594626846731 19 3474412854097202 7 41479
      "OOEOEEOEEEOEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (bH6_3 j)=832918594626846731+3553786003741212672*j by
    unfold X bH6_3; omega]
  exact liftAffine (z:=6778308875544) book (by decide) (by decide) j

theorem h6_3_0 (j : Nat) :
    Path (Y (bH6_3 j)) 15 (500315450989997078+2134679257557320832*j) 7 41257
      "OEEEOOEEOOEOEEO" := by
  have book : Path 7496267351641620581 15 500315450989997078 7 41257
      "OEEEOOEEOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (bH6_3 j)=7496267351641620581+31984074033670914048*j by
    unfold Y bH6_3; omega]
  exact liftAffine (z:=976076478078336) book (by decide) (by decide) j

theorem h6_3_1 (j : Nat) :
    Path (X (bH6_4 j)) 26 (500315450989997078+2134679257557320832*j) 8 1342409
      "OOOEEEOOEEEOEEEEEEOOEEEEEE" := by
  have book : Path 5117451845387346329303 26 500315450989997078 8 1342409
      "OOOEEEOOEEEOEEEEEEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (bH6_4 j)=5117451845387346329303+21834461206986010656768*j by
    unfold X bH6_4; omega]
  exact liftAffine (z:=325358826026112) book (by decide) (by decide) j

theorem h6_4_0 (j : Nat) :
    Path (Y (bH6_4 j)) 33 (25645075577698209599+109418989131512359209*j) 14 3026617207
      "OEOEEOEOEEOEEOOOOOEOEEEEOEEEEOOEE" := by
  have book : Path 46057066608486116963729 33 25645075577698209599 14 3026617207
      "OEOEEOEOEEOEEOOOOOEOEEEEOEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (bH6_4 j)=46057066608486116963729+196510150862874095910912*j by
    unfold Y bH6_4; omega]
  exact liftAffine (z:=22876792454961) book (by decide) (by decide) j

theorem h6_4_1 (j : Nat) :
    Path (X (bH6_5 j)) 39 (25645075577698209599+109418989131512359209*j) 21 386949797755
      "OOOEOOOEEEEEOOOOEOOOOEEOOEOOOEEEOEEEEEO" := by
  have book : Path 1347806247344815494119 39 25645075577698209599 21 386949797755
      "OOOEOOOEEEEEOOOOEOOOOEEOOEOOOEEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (bH6_5 j)=1347806247344815494119+5750639988671212683264*j by
    unfold X bH6_5; omega]
  exact liftAffine (z:=10460353203) book (by decide) (by decide) j

theorem h6_5_0 (j : Nat) :
    Path (Y (bH6_5 j)) 28 (24015141647519859743+102464604362751399936*j) 12 76325615
      "OEOEOOEEEOOOEEOEEOEEOEEOEOEE" := by
  have book : Path 12130256226103339447073 28 24015141647519859743 12 76325615
      "OEOEOOEEEOOOEEOEEOEEOEEOEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (bH6_5 j)=12130256226103339447073+51755759898040914149376*j by
    unfold Y bH6_5; omega]
  exact liftAffine (z:=192805230237696) book (by decide) (by decide) j

theorem h6_5_1 (j : Nat) :
    Path (X (bH6_6 j)) 0 (24015141647519859743+102464604362751399936*j) 0 0
      "" := by
  have book : Path 24015141647519859743 0 24015141647519859743 0 0
      "" := by
    unfold Path
    decide +kernel
  rw [show X (bH6_6 j)=24015141647519859743+102464604362751399936*j by
    unfold X bH6_6; omega]
  exact liftAffine (z:=102464604362751399936) book (by decide) (by decide) j

theorem h6_6_0 (j : Nat) :
    Path (Y (bH6_6 j)) 3 (243153309181138579901+1037454119172857924352*j) 2 7
      "OEO" := by
  have book : Path 216136274827678737689 3 243153309181138579901 2 7
      "OEO" := by
    unfold Path
    decide +kernel
  rw [show Y (bH6_6 j)=216136274827678737689+922181439264762599424*j by
    unfold Y bH6_6; omega]
  exact liftAffine (z:=115272679908095324928) book (by decide) (by decide) j

theorem h6_6_1 (j : Nat) :
    Path (X (bH6_7 j)) 4 (243153309181138579901+1037454119172857924352*j) 2 5
      "OOEE" := by
  have book : Path 432272549655357475379 4 243153309181138579901 2 5
      "OOEE" := by
    unfold Path
    decide +kernel
  rw [show X (bH6_7 j)=432272549655357475379+1844362878529525198848*j by
    unfold X bH6_7; omega]
  exact liftAffine (z:=115272679908095324928) book (by decide) (by decide) j

theorem h6_7_0 (j : Nat) :
    Path (Y (bH6_7 j)) 11 (1384834081195703318345+5908625413101667397286*j) 6 7483
      "OEEOEEOEOOO" := by
  have book : Path 3890452946898217278413 11 1384834081195703318345 6 7483
      "OEEOEEOEOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (bH6_7 j)=3890452946898217278413+16599265906765726789632*j by
    unfold Y bH6_7; omega]
  exact liftAffine (z:=8105110306037952534) book (by decide) (by decide) j

theorem h6_7_1 (j : Nat) :
    Path (Y (aH6 j)) 66 (1384834081195703318345+5908625413101667397286*j) 38 5927484912834604697
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEEEE" := by
  have book : Path 75643179917255231302847 66 1384834081195703318345 38 5927484912834604697
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (aH6 j)=75643179917255231302847+322744234313622315073536*j by
    unfold Y aH6; omega]
  exact liftAffine (z:=4374) book (by decide) (by decide) j

theorem h5_0_0 (j : Nat) :
    Path (X (aH5 j)) 14 (257622646446706657223+265933054396600418304*j) 5 18449
      "OEEEEEOEOEEOEO" := by
  have book : Path 17369915388406756674581 14 257622646446706657223 5 18449
      "OEEEEEOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (aH5 j)=17369915388406756674581+17930235239645684170752*j by
    unfold X aH5; omega]
  exact liftAffine (z:=1094374709451030528) book (by decide) (by decide) j

theorem h5_0_1 (j : Nat) :
    Path (X (bH5_1 j)) 18 (257622646446706657223+265933054396600418304*j) 8 257033
      "OOOEEEEEEOEOEOOOEE" := by
  have book : Path 10293283193129929881239 18 257622646446706657223 8 257033
      "OOOEEEEEEOEOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (bH5_1 j)=10293283193129929881239+10625324586456701730816*j by
    unfold X bH5_1; omega]
  exact liftAffine (z:=40532396646334464) book (by decide) (by decide) j

theorem h5_1_0 (j : Nat) :
    Path (Y (bH5_1 j)) 58 (595575512858492516729+614787626176508399616*j) 32 124860511459462703
      "OEOEEOOOOEOEOOOEOEEEOOOOOOEEEOOOEOOOOEOEEOEOEEOEEOEOOEEOEE" := by
  have book : Path 92639548738169368931153 58 595575512858492516729 32 124860511459462703
      "OEOEEOOOOEOEOOOEOEEEOOOOOOEEEOOOEOOOOEOEEOEOEEOEEOEOOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (bH5_1 j)=92639548738169368931153+95627921278110315577344*j by
    unfold Y bH5_1; omega]
  exact liftAffine (z:=331776) book (by decide) (by decide) j

theorem h5_1_1 (j : Nat) :
    Path (X (bH5_2 j)) 12 (595575512858492516729+614787626176508399616*j) 7 4691
      "OOOEOOEOEEEO" := by
  have book : Path 1115444581924273136039 12 595575512858492516729 7 4691
      "OOOEOOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (bH5_2 j)=1115444581924273136039+1151426665212152905728*j by
    unfold X bH5_2; omega]
  exact liftAffine (z:=281110025686560768) book (by decide) (by decide) j

theorem h5_2_0 (j : Nat) :
    Path (Y (bH5_2 j)) 18 (6783977326153766323358+7002815304416790989376*j) 11 898661
      "OEOEOOOOOEEEOEOOEO" := by
  have book : Path 10039001237318458224353 18 6783977326153766323358 11 898661
      "OEOEOOOOOEEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (bH5_2 j)=10039001237318458224353+10362839986909376151552*j by
    unfold Y bH5_2; omega]
  exact liftAffine (z:=39531097362172608) book (by decide) (by decide) j

theorem h5_2_1 (j : Nat) :
    Path (X (bH5_3 j)) 4 (6783977326153766323358+7002815304416790989376*j) 2 5
      "OOEE" := by
  have book : Path 12060404135384473463747 4 6783977326153766323358 2 5
      "OOEE" := by
    unfold Path
    decide +kernel
  rw [show X (bH5_3 j)=12060404135384473463747+12449449430074295092224*j by
    unfold X bH5_3; omega]
  exact liftAffine (z:=778090589379643443264) book (by decide) (by decide) j

theorem h5_3_0 (j : Nat) :
    Path (Y (bH5_3 j)) 10 (8585971303413360503000+8862938119652501095929*j) 4 275
      "OEEOOEEOEE" := by
  have book : Path 108543637218460261173725 10 8585971303413360503000 4 275
      "OEEOOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (bH5_3 j)=108543637218460261173725+112045044870668655830016*j by
    unfold Y bH5_3; omega]
  exact liftAffine (z:=109418989131512359209) book (by decide) (by decide) j

theorem h5_3_1 (j : Nat) :
    Path (Y (aH5 j)) 66 (8585971303413360503000+8862938119652501095929*j) 39 54675942885922917323
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEEEO" := by
  have book : Path 156329238495660810071231 66 8585971303413360503000 39 54675942885922917323
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (aH5 j)=156329238495660810071231+161372117156811157536768*j by
    unfold Y aH5; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r14_0_0 (j : Nat) :
    Path (X (aR14 j)) 14 (58172855649256343495+531866108793200836608*j) 5 18449
      "OEEEEEOEOEEOEO" := by
  have book : Path 3922238958672493546517 14 58172855649256343495 5 18449
      "OEEEEEOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (aR14 j)=3922238958672493546517+35860470479291368341504*j by
    unfold X aR14; omega]
  exact liftAffine (z:=2188749418902061056) book (by decide) (by decide) j

theorem r14_0_1 (j : Nat) :
    Path (X (bR14_1 j)) 18 (58172855649256343495+531866108793200836608*j) 8 257033
      "OOOEEEEEEOEOEOOOEE" := by
  have book : Path 2324289753287403583127 18 58172855649256343495 8 257033
      "OOOEEEEEEOEOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (bR14_1 j)=2324289753287403583127+21250649172913403461632*j by
    unfold X bR14_1; omega]
  exact liftAffine (z:=81064793292668928) book (by decide) (by decide) j

theorem r14_1_0 (j : Nat) :
    Path (Y (bR14_1 j)) 58 (134484793226111217017+1229575252353016799232*j) 32 124860511459462703
      "OEOEEOOOOEOEOOOEOEEEOOOOOOEEEOOOEOOOOEOEEOEOEEOEEOEOOEEOEE" := by
  have book : Path 20918607779586632248145 58 134484793226111217017 32 124860511459462703
      "OEOEEOOOOEOEOOOEOEEEOOOOOOEEEOOOEOOOOEOEEOEOEEOEEOEOOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (bR14_1 j)=20918607779586632248145+191255842556220631154688*j by
    unfold Y bR14_1; omega]
  exact liftAffine (z:=663552) book (by decide) (by decide) j

theorem r14_1_1 (j : Nat) :
    Path (X (bR14_2 j)) 12 (134484793226111217017+1229575252353016799232*j) 7 4691
      "OOOEOOEOEEEO" := by
  have book : Path 251874583015158456743 12 134484793226111217017 7 4691
      "OOOEOOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (bR14_2 j)=251874583015158456743+2302853330424305811456*j by
    unfold X bR14_2; omega]
  exact liftAffine (z:=562220051373121536) book (by decide) (by decide) j

theorem r14_2_0 (j : Nat) :
    Path (Y (bR14_2 j)) 18 (1531865847841173081326+14005630608833581978752*j) 11 898661
      "OEOEOOOOOEEEOEOOEO" := by
  have book : Path 2266871247136426110689 18 1531865847841173081326 11 898661
      "OEOEOOOOOEEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (bR14_2 j)=2266871247136426110689+20725679973818752303104*j by
    unfold Y bR14_2; omega]
  exact liftAffine (z:=79062194724345216) book (by decide) (by decide) j

theorem r14_2_1 (j : Nat) :
    Path (X (bR14_3 j)) 4 (1531865847841173081326+14005630608833581978752*j) 2 5
      "OOEE" := by
  have book : Path 2723317062828752144579 4 1531865847841173081326 2 5
      "OOEE" := by
    unfold Path
    decide +kernel
  rw [show X (bR14_3 j)=2723317062828752144579+24898898860148590184448*j by
    unfold X bR14_3; omega]
  exact liftAffine (z:=1556181178759286886528) book (by decide) (by decide) j

theorem r14_3_0 (j : Nat) :
    Path (Y (bR14_3 j)) 11 (2908151570510977021580+26588814358957503287787*j) 5 1081
      "OEEOOEEOOEE" := by
  have book : Path 24509853565458769301213 11 2908151570510977021580 5 1081
      "OEEOOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (bR14_3 j)=24509853565458769301213+224090089741337311660032*j by
    unfold Y bR14_3; omega]
  exact liftAffine (z:=109418989131512359209) book (by decide) (by decide) j

theorem r14_3_1 (j : Nat) :
    Path (Y (aR14 j)) 67 (2908151570510977021580+26588814358957503287787*j) 40 182474572731478303585
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEEOEO" := by
  have book : Path 35300150628052441918655 67 2908151570510977021580 40 182474572731478303585
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (aR14 j)=35300150628052441918655+322744234313622315073536*j by
    unfold Y aR14; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r78_0_0 (j : Nat) :
    Path (X (aR78 j)) 34 (6083847644264792102+9983749980331966464*j) 14 11127993107
      "OEEEEEOEOEEOEOOOOEOEOEOOEEEEEOEEEO" := by
  have book : Path 21852474198318177717269 34 6083847644264792102 14 11127993107
      "OEEEEEOEOEEOEOOOOEOEOEOOEEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (aR78 j)=21852474198318177717269+35860470479291368341504*j by
    unfold X aR78; omega]
  exact liftAffine (z:=2087354105856) book (by decide) (by decide) j

theorem r78_0_1 (j : Nat) :
    Path (X (bR78_1 j)) 24 (6083847644264792102+9983749980331966464*j) 9 13878353
      "OEEEOEEEEOEEOEOEEOOEOOEE" := by
  have book : Path 5185694560733708188613 24 6083847644264792102 9 13878353
      "OEEEOEEEEOEEOEOEEOOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (bR78_1 j)=5185694560733708188613+8509857740691213385728*j by
    unfold X bR78_1; omega]
  exact liftAffine (z:=507227047723008) book (by decide) (by decide) j

theorem r78_1_0 (j : Nat) :
    Path (Y (bR78_1 j)) 57 (22225732167338448101+36472996377170786403*j) 29 125374148293273795
      "OOOOEOOOEOOEOEOEEEEOEOEOOOEEOOEEEEOOOOOEOEEEOOEEEEEOEOEEO" := by
  have book : Path 46671251046603373697519 57 22225732167338448101 29 125374148293273795
      "OOOOEOOOEOOEOEOEEEEOEOEOOOEEOOEEEEOOOOOEOEEEOOEEEEEOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (bR78_1 j)=46671251046603373697519+76588719666220920471552*j by
    unfold Y bR78_1; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) j

theorem r78_1_1 (j : Nat) :
    Path (X (bR78_2 j)) 27 (22225732167338448101+36472996377170786403*j) 11 29445949
      "OEOOEEEEEEEOOEEOOOOOOEEEEEE" := by
  have book : Path 16839614978727736349657 27 22225732167338448101 11 29445949
      "OEOOEEEEEEEOOEEOOOOOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (bR78_2 j)=16839614978727736349657+27634239965091669737472*j by
    unfold X bR78_2; omega]
  exact liftAffine (z:=205891132094649) book (by decide) (by decide) j

theorem r78_2_0 (j : Nat) :
    Path (Y (bR78_2 j)) 27 (5400852916663242888491+8862938119652501095929*j) 14 166477813
      "OOEEEEOOOOOEOEEOEOEOEOOEEEO" := by
  have book : Path 151556534808549627146915 27 5400852916663242888491 14 166477813
      "OOEEEEOOOOOEOEEOEOEOEOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (bR78_2 j)=151556534808549627146915+248708159685825027637248*j by
    unfold Y bR78_2; omega]
  exact liftAffine (z:=1853020188851841) book (by decide) (by decide) j

theorem r78_2_1 (j : Nat) :
    Path (Y (aR78 j)) 67 (5400852916663242888491+8862938119652501095929*j) 39 36229198812213365707
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEEOEE" := by
  have book : Path 196672267784863599455423 67 5400852916663242888491 39 36229198812213365707
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (aR78 j)=196672267784863599455423+322744234313622315073536*j by
    unfold Y aR78; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem y65 (j : Nat) :
    Path (Y (Base0Corte58Q12.aQ (14+32*j))) 65 (3877535427347969362106+8862938119652501095929*j) 39 36229198812213365707
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEEO" := by
  have book : Path 35300150628052441918655 65 3877535427347969362106 39 36229198812213365707
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (Base0Corte58Q12.aQ (14+32*j))=35300150628052441918655+80686058578405578768384*j by
    unfold Y Base0Corte58Q12.aQ; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

-- Logical lemmas follow the generated physical certificates.

def Delta (z : Nat) : Prop :=
  (z%32=30 ∧ z%4096≠862) ∨ z%64=14

def Removed (i : Nat) : Prop := ∃ z, i=Base0Corte58Q12.aQ z ∧ Delta z

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
    ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i →
    ¬Base0K1L15Odds.Removed i → ¬Base0K1L15Even24.Removed i →
    ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed i →
    ¬Base0K1L15Even12.Removed i →
    ¬CollatzResidualBase0Rank0K1L15Exit147.Removed i →
    ¬Base0K1Q9.Removed i → ¬Base0Reserve15.Removed i →
    ¬Base0Corte58Q12.Removed58 i → ¬Base0Corte58Q12.RemovedQ12 i →
    ¬Removed i → Transfer i

theorem removedPhase {i : Nat} (hit : Removed i) : i%32=17 := by
  rcases hit with ⟨z,rfl,_⟩
  unfold Base0Corte58Q12.aQ
  omega

def SourcePhase (i : Nat) : Prop :=
  i%128=101 ∨ i%128=39 ∨ i%128=3 ∨ i%128=71 ∨
  i%128=59 ∨ i%128=119 ∨ i%128=95 ∨ i%128=7 ∨
  i%128=55 ∨ i%128=107 ∨ i%128=65 ∨ i%128=29

private theorem sourceEligible (i : Nat) (phase : SourcePhase i)
    (ternary : i%3≠2) : Eligible0 i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold SourcePhase at phase
    omega
  · rintro ⟨m,hm⟩
    unfold SourcePhase at phase
    omega
  · rintro (⟨c,_,_,entry,_,_⟩ | ⟨c,k,d,entry,book,_⟩)
    · unfold SourcePhase at phase
      omega
    · have modular : (81*c+25)%32=2 ∨ (81*c+25)%32=9 ∨
          (81*c+25)%32=16 := by
        unfold SourcePhase at phase
        omega
      rw [Nat.mul_assoc] at book
      rcases modular with h | h | h <;> omega

private theorem sourceNotHigh {i q' : Nat}
    (eq : i=Base0K1L15.a q') (phase : i%32≠17) : False := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
  omega

theorem sourceTransfer (rem : Remaining0) (i : Nat)
    (phase : SourcePhase i) (ternary : i%3≠2) : Transfer i := by
  have odd : i%2=1 := by unfold SourcePhase at phase; omega
  have no15 : i%32≠15 := by unfold SourcePhase at phase; omega
  have no17 : i%32≠17 := by unfold SourcePhase at phase; omega
  have no103 : i%128≠103 := by unfold SourcePhase at phase; omega
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer _ direct
  · have no45 : ¬Excluded i := by
      intro hit
      have ph := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
      unfold SourcePhase at phase
      omega
    have noOld : ¬Base0K1FirstCut.Retired i := by
      intro hit
      have ph := Base0K1FirstCut.retired_phase hit
      omega
    have noQ0 : ¬Base0K1Q0.Removed i := by
      intro hit
      have ph := Base0K1Q0.removed_phase hit
      omega
    have noQ3 : ¬Base0K1Q3.Removed i := by
      intro hit
      have ph := Base0K1Q3.removed_phase hit
      omega
    have noQ6 : ¬Base0K1Q6.Removed i := by
      intro hit
      have ph := Base0K1Q6.removed_phase hit
      omega
    have noD17 : ¬Base0K1Direct17.Removed i := by
      intro hit
      have ph := Base0K1L15.direct17_phase hit
      omega
    have noL15 : ¬Base0K1L15.Removed i := by
      intro hit
      have ph := Base0K1L15.removed_phase hit
      omega
    have noOdds : ¬Base0K1L15Odds.Removed i := by
      intro hit
      have ph := Base0K1L15Odds.removed_phase hit
      omega
    have no24 : ¬Base0K1L15Even24.Removed i := by
      rintro ⟨q,n,d,t,h,δ,eq,_⟩
      exact sourceNotHigh eq no17
    have noAdaptive : ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed i := by
      rintro ⟨q,n,d,t,h,δ,eq,_⟩
      exact sourceNotHigh eq no17
    have no12 : ¬Base0K1L15Even12.Removed i := by
      rintro ⟨q,n,d,t,h,δ,eq,_⟩
      exact sourceNotHigh eq no17
    have noExit : ¬CollatzResidualBase0Rank0K1L15Exit147.Removed i := by
      rintro ⟨q,n,d,t,h,δ,eq,_⟩
      exact sourceNotHigh eq no17
    have noQ9 : ¬Base0K1Q9.Removed i := by
      intro hit
      have ph := Base0K1Q9.removedPhase hit
      omega
    have noReserve : ¬Base0Reserve15.Removed i := by
      intro hit
      have ph := Base0Reserve15.removedPhase hit
      omega
    have no58 : ¬Base0Corte58Q12.Removed58 i := by
      intro hit
      have ph := Base0Corte58Q12.removed58Phase hit
      omega
    have noQ12 : ¬Base0Corte58Q12.RemovedQ12 i := by
      intro hit
      have ph := Base0Corte58Q12.removedQ12Phase hit
      omega
    have noNew : ¬Removed i := by
      intro hit
      have ph := removedPhase hit
      omega
    exact rem i odd (sourceEligible i phase ternary) no15 direct no45 no103
      noOld noQ0 noQ3 noQ6 noD17 noL15 noOdds no24 noAdaptive no12
      noExit noQ9 noReserve no58 noQ12 noNew

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

theorem pricesH7 (j : Nat) :
    bH7_1 j<aH7 j ∧ bH7_2 j<aH7 j ∧ bH7_3 j<aH7 j ∧ bH7_4 j<aH7 j ∧ bH7_5 j<aH7 j := by
  unfold aH7 bH7_1 bH7_2 bH7_3 bH7_4 bH7_5
  omega

theorem positiveH7 (j : Nat) :
    0<bH7_1 j ∧ 0<bH7_2 j ∧ 0<bH7_3 j ∧ 0<bH7_4 j ∧ 0<bH7_5 j := by
  unfold bH7_1 bH7_2 bH7_3 bH7_4 bH7_5
  omega

theorem payH7_1 (rem : Remaining0) (j : Nat) : Transfer (bH7_1 j) :=
  sourceTransfer rem _ (by unfold bH7_1 SourcePhase; omega)
    (by unfold bH7_1; omega)

theorem payH7_2 (rem : Remaining0) (j : Nat) : Transfer (bH7_2 j) :=
  sourceTransfer rem _ (by unfold bH7_2 SourcePhase; omega)
    (by unfold bH7_2; omega)

theorem payH7_3 (rem : Remaining0) (j : Nat) : Transfer (bH7_3 j) :=
  sourceTransfer rem _ (by unfold bH7_3 SourcePhase; omega)
    (by unfold bH7_3; omega)

theorem payH7_4 (rem : Remaining0) (j : Nat) : Transfer (bH7_4 j) :=
  sourceTransfer rem _ (by unfold bH7_4 SourcePhase; omega)
    (by unfold bH7_4; omega)

theorem payH7_5 (rem : Remaining0) (j : Nat) : Transfer (bH7_5 j) :=
  sourceTransfer rem _ (by unfold bH7_5 SourcePhase; omega)
    (by unfold bH7_5; omega)

theorem transferH7 (rem : Remaining0) (j : Nat) : Transfer (aH7 j) := by
  intro hx
  have hx1 : Converges (X (bH7_1 j)) :=
    (meeting (h7_0_0 j) (h7_0_1 j)).mp hx
  have hy1 : Converges (Y (bH7_1 j)) := (payH7_1 rem j) hx1
  have hx2 : Converges (X (bH7_2 j)) :=
    (meeting (h7_1_0 j) (h7_1_1 j)).mp hy1
  have hy2 : Converges (Y (bH7_2 j)) := (payH7_2 rem j) hx2
  have hx3 : Converges (X (bH7_3 j)) :=
    (meeting (h7_2_0 j) (h7_2_1 j)).mp hy2
  have hy3 : Converges (Y (bH7_3 j)) := (payH7_3 rem j) hx3
  have hx4 : Converges (X (bH7_4 j)) :=
    (meeting (h7_3_0 j) (h7_3_1 j)).mp hy3
  have hy4 : Converges (Y (bH7_4 j)) := (payH7_4 rem j) hx4
  have hx5 : Converges (X (bH7_5 j)) :=
    (meeting (h7_4_0 j) (h7_4_1 j)).mp hy4
  have hy5 : Converges (Y (bH7_5 j)) := (payH7_5 rem j) hx5
  exact (meeting (h7_5_0 j) (h7_5_1 j)).mp hy5

theorem pricesH6 (j : Nat) :
    bH6_1 j<aH6 j ∧ bH6_2 j<aH6 j ∧ bH6_3 j<aH6 j ∧ bH6_4 j<aH6 j ∧ bH6_5 j<aH6 j ∧ bH6_6 j<aH6 j ∧ bH6_7 j<aH6 j := by
  unfold aH6 bH6_1 bH6_2 bH6_3 bH6_4 bH6_5 bH6_6 bH6_7
  omega

theorem positiveH6 (j : Nat) :
    0<bH6_1 j ∧ 0<bH6_2 j ∧ 0<bH6_3 j ∧ 0<bH6_4 j ∧ 0<bH6_5 j ∧ 0<bH6_6 j ∧ 0<bH6_7 j := by
  unfold bH6_1 bH6_2 bH6_3 bH6_4 bH6_5 bH6_6 bH6_7
  omega

theorem payH6_1 (rem : Remaining0) (j : Nat) : Transfer (bH6_1 j) :=
  sourceTransfer rem _ (by unfold bH6_1 SourcePhase; omega)
    (by unfold bH6_1; omega)

theorem payH6_2 (rem : Remaining0) (j : Nat) : Transfer (bH6_2 j) :=
  sourceTransfer rem _ (by unfold bH6_2 SourcePhase; omega)
    (by unfold bH6_2; omega)

theorem payH6_3 (rem : Remaining0) (j : Nat) : Transfer (bH6_3 j) :=
  sourceTransfer rem _ (by unfold bH6_3 SourcePhase; omega)
    (by unfold bH6_3; omega)

theorem payH6_4 (rem : Remaining0) (j : Nat) : Transfer (bH6_4 j) :=
  sourceTransfer rem _ (by unfold bH6_4 SourcePhase; omega)
    (by unfold bH6_4; omega)

theorem payH6_5 (rem : Remaining0) (j : Nat) : Transfer (bH6_5 j) :=
  sourceTransfer rem _ (by unfold bH6_5 SourcePhase; omega)
    (by unfold bH6_5; omega)

theorem payH6_6 (rem : Remaining0) (j : Nat) : Transfer (bH6_6 j) :=
  sourceTransfer rem _ (by unfold bH6_6 SourcePhase; omega)
    (by unfold bH6_6; omega)

theorem payH6_7 (rem : Remaining0) (j : Nat) : Transfer (bH6_7 j) :=
  sourceTransfer rem _ (by unfold bH6_7 SourcePhase; omega)
    (by unfold bH6_7; omega)

theorem transferH6 (rem : Remaining0) (j : Nat) : Transfer (aH6 j) := by
  intro hx
  have hx1 : Converges (X (bH6_1 j)) :=
    (meeting (h6_0_0 j) (h6_0_1 j)).mp hx
  have hy1 : Converges (Y (bH6_1 j)) := (payH6_1 rem j) hx1
  have hx2 : Converges (X (bH6_2 j)) :=
    (meeting (h6_1_0 j) (h6_1_1 j)).mp hy1
  have hy2 : Converges (Y (bH6_2 j)) := (payH6_2 rem j) hx2
  have hx3 : Converges (X (bH6_3 j)) :=
    (meeting (h6_2_0 j) (h6_2_1 j)).mp hy2
  have hy3 : Converges (Y (bH6_3 j)) := (payH6_3 rem j) hx3
  have hx4 : Converges (X (bH6_4 j)) :=
    (meeting (h6_3_0 j) (h6_3_1 j)).mp hy3
  have hy4 : Converges (Y (bH6_4 j)) := (payH6_4 rem j) hx4
  have hx5 : Converges (X (bH6_5 j)) :=
    (meeting (h6_4_0 j) (h6_4_1 j)).mp hy4
  have hy5 : Converges (Y (bH6_5 j)) := (payH6_5 rem j) hx5
  have hx6 : Converges (X (bH6_6 j)) :=
    (meeting (h6_5_0 j) (h6_5_1 j)).mp hy5
  have hy6 : Converges (Y (bH6_6 j)) := (payH6_6 rem j) hx6
  have hx7 : Converges (X (bH6_7 j)) :=
    (meeting (h6_6_0 j) (h6_6_1 j)).mp hy6
  have hy7 : Converges (Y (bH6_7 j)) := (payH6_7 rem j) hx7
  exact (meeting (h6_7_0 j) (h6_7_1 j)).mp hy7

theorem pricesH5 (j : Nat) :
    bH5_1 j<aH5 j ∧ bH5_2 j<aH5 j ∧ bH5_3 j<aH5 j := by
  unfold aH5 bH5_1 bH5_2 bH5_3
  omega

theorem positiveH5 (j : Nat) :
    0<bH5_1 j ∧ 0<bH5_2 j ∧ 0<bH5_3 j := by
  unfold bH5_1 bH5_2 bH5_3
  omega

theorem payH5_1 (rem : Remaining0) (j : Nat) : Transfer (bH5_1 j) :=
  sourceTransfer rem _ (by unfold bH5_1 SourcePhase; omega)
    (by unfold bH5_1; omega)

theorem payH5_2 (rem : Remaining0) (j : Nat) : Transfer (bH5_2 j) :=
  sourceTransfer rem _ (by unfold bH5_2 SourcePhase; omega)
    (by unfold bH5_2; omega)

theorem payH5_3 (rem : Remaining0) (j : Nat) : Transfer (bH5_3 j) :=
  sourceTransfer rem _ (by unfold bH5_3 SourcePhase; omega)
    (by unfold bH5_3; omega)

theorem transferH5 (rem : Remaining0) (j : Nat) : Transfer (aH5 j) := by
  intro hx
  have hx1 : Converges (X (bH5_1 j)) :=
    (meeting (h5_0_0 j) (h5_0_1 j)).mp hx
  have hy1 : Converges (Y (bH5_1 j)) := (payH5_1 rem j) hx1
  have hx2 : Converges (X (bH5_2 j)) :=
    (meeting (h5_1_0 j) (h5_1_1 j)).mp hy1
  have hy2 : Converges (Y (bH5_2 j)) := (payH5_2 rem j) hx2
  have hx3 : Converges (X (bH5_3 j)) :=
    (meeting (h5_2_0 j) (h5_2_1 j)).mp hy2
  have hy3 : Converges (Y (bH5_3 j)) := (payH5_3 rem j) hx3
  exact (meeting (h5_3_0 j) (h5_3_1 j)).mp hy3

theorem pricesR14 (j : Nat) :
    bR14_1 j<aR14 j ∧ bR14_2 j<aR14 j ∧ bR14_3 j<aR14 j := by
  unfold aR14 bR14_1 bR14_2 bR14_3
  omega

theorem positiveR14 (j : Nat) :
    0<bR14_1 j ∧ 0<bR14_2 j ∧ 0<bR14_3 j := by
  unfold bR14_1 bR14_2 bR14_3
  omega

theorem payR14_1 (rem : Remaining0) (j : Nat) : Transfer (bR14_1 j) :=
  sourceTransfer rem _ (by unfold bR14_1 SourcePhase; omega)
    (by unfold bR14_1; omega)

theorem payR14_2 (rem : Remaining0) (j : Nat) : Transfer (bR14_2 j) :=
  sourceTransfer rem _ (by unfold bR14_2 SourcePhase; omega)
    (by unfold bR14_2; omega)

theorem payR14_3 (rem : Remaining0) (j : Nat) : Transfer (bR14_3 j) :=
  sourceTransfer rem _ (by unfold bR14_3 SourcePhase; omega)
    (by unfold bR14_3; omega)

theorem transferR14 (rem : Remaining0) (j : Nat) : Transfer (aR14 j) := by
  intro hx
  have hx1 : Converges (X (bR14_1 j)) :=
    (meeting (r14_0_0 j) (r14_0_1 j)).mp hx
  have hy1 : Converges (Y (bR14_1 j)) := (payR14_1 rem j) hx1
  have hx2 : Converges (X (bR14_2 j)) :=
    (meeting (r14_1_0 j) (r14_1_1 j)).mp hy1
  have hy2 : Converges (Y (bR14_2 j)) := (payR14_2 rem j) hx2
  have hx3 : Converges (X (bR14_3 j)) :=
    (meeting (r14_2_0 j) (r14_2_1 j)).mp hy2
  have hy3 : Converges (Y (bR14_3 j)) := (payR14_3 rem j) hx3
  exact (meeting (r14_3_0 j) (r14_3_1 j)).mp hy3

theorem pricesR78 (j : Nat) :
    bR78_1 j<aR78 j ∧ bR78_2 j<aR78 j := by
  unfold aR78 bR78_1 bR78_2
  omega

theorem positiveR78 (j : Nat) :
    0<bR78_1 j ∧ 0<bR78_2 j := by
  unfold bR78_1 bR78_2
  omega

theorem payR78_1 (rem : Remaining0) (j : Nat) : Transfer (bR78_1 j) :=
  sourceTransfer rem _ (by unfold bR78_1 SourcePhase; omega)
    (by unfold bR78_1; omega)

theorem payR78_2 (rem : Remaining0) (j : Nat) : Transfer (bR78_2 j) :=
  sourceTransfer rem _ (by unfold bR78_2 SourcePhase; omega)
    (by unfold bR78_2; omega)

theorem transferR78 (rem : Remaining0) (j : Nat) : Transfer (aR78 j) := by
  intro hx
  have hx1 : Converges (X (bR78_1 j)) :=
    (meeting (r78_0_0 j) (r78_0_1 j)).mp hx
  have hy1 : Converges (Y (bR78_1 j)) := (payR78_1 rem j) hx1
  have hx2 : Converges (X (bR78_2 j)) :=
    (meeting (r78_1_0 j) (r78_1_1 j)).mp hy1
  have hy2 : Converges (Y (bR78_2 j)) := (payR78_2 rem j) hx2
  exact (meeting (r78_2_0 j) (r78_2_1 j)).mp hy2

theorem aH7FromQ (j : Nat) : aH7 j=Base0Corte58Q12.aQ (94+128*j) := by
  unfold aH7 Base0Corte58Q12.aQ
  omega
theorem aH6FromQ (j : Nat) : aH6 j=Base0Corte58Q12.aQ (30+128*j) := by
  unfold aH6 Base0Corte58Q12.aQ
  omega
theorem aH5FromQ (j : Nat) : aH5 j=Base0Corte58Q12.aQ (62+64*j) := by
  unfold aH5 Base0Corte58Q12.aQ
  omega
theorem aR14FromQ (j : Nat) : aR14 j=Base0Corte58Q12.aQ (14+128*j) := by
  unfold aR14 Base0Corte58Q12.aQ
  omega
theorem aR78FromQ (j : Nat) : aR78 j=Base0Corte58Q12.aQ (78+128*j) := by
  unfold aR78 Base0Corte58Q12.aQ
  omega

theorem selectorCases (z : Nat) (phase : z%32=30 ∨ z%64=14) :
    (∃ j, z=94+128*j) ∨ (∃ j, z=30+128*j) ∨
    (∃ j, z=62+64*j) ∨ (∃ j, z=14+128*j) ∨
    (∃ j, z=78+128*j) := by
  by_cases p94 : z%128=94
  · exact Or.inl ⟨z/128,by omega⟩
  by_cases p30 : z%128=30
  · exact Or.inr (Or.inl ⟨z/128,by omega⟩)
  by_cases p62 : z%64=62
  · exact Or.inr (Or.inr (Or.inl ⟨z/64,by omega⟩))
  by_cases p14 : z%128=14
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z/128,by omega⟩)))
  have p78 : z%128=78 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨z/128,by omega⟩)))

theorem selector (rem : Remaining0) (z : Nat)
    (phase : z%32=30 ∨ z%64=14) :
    Transfer (Base0Corte58Q12.aQ z) := by
  rcases selectorCases z phase with ⟨j,rfl⟩ | ⟨j,rfl⟩ |
    ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · have paid := transferH7 rem j
    rw [aH7FromQ] at paid
    exact paid
  · have paid := transferH6 rem j
    rw [aH6FromQ] at paid
    exact paid
  · have paid := transferH5 rem j
    rw [aH5FromQ] at paid
    exact paid
  · have paid := transferR14 rem j
    rw [aR14FromQ] at paid
    exact paid
  · have paid := transferR78 rem j
    rw [aR78FromQ] at paid
    exact paid

theorem transferRemoved (rem : Remaining0) {i : Nat}
    (hit : Removed i) : Transfer i := by
  rcases hit with ⟨z,rfl,delta⟩
  exact selector rem z (delta.elim (fun h => Or.inl h.1) Or.inr)

theorem restore (rem : Remaining0) : Base0Corte58Q12.Remaining0 := by
  intro i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve no58 noQ12
  by_cases hit : Removed i
  · exact transferRemoved rem hit
  · exact rem i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve no58
      noQ12 hit


end Base0Q12H5H4R0
