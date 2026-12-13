import Base0Reserve15

namespace Base0Corte58Q12

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (liftAffine)
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def a58 (j : Nat) := 216853273223859761+288230376151711744*j
def b58 (j : Nat) := 19560894266152483+25999348907114496*j
def a13 (j : Nat) := 80499285294659269602993+765023370224882524618752*j
def b13_1 (j : Nat) := 6731023392828205029+63968148067341828096*j
def b13_2 (j : Nat) := 95730110475778915999+909769216957750444032*j
def b13_3 (j : Nat) := 646178245711507685733+6140942214464815497216*j
def a12 (j : Nat) := 463010970407100531912369+765023370224882524618752*j
def b12_1 (j : Nat) := 38715097426499119077+63968148067341828096*j
def b12_2 (j : Nat) := 550614718954654138015+909769216957750444032*j
def b12_3 (j : Nat) := 6452516237749853179+10661358011223638016*j
def b12_4 (j : Nat) := 38715097426499119111+63968148067341828096*j
def b12_5 (j : Nat) := 3716649352943915434341+6140942214464815497216*j
def aQ (z : Nat) := 44721+93386641873154605056*z
def qQ (z : Nat) := 12+27021597764222976*z
def z13 (j : Nat) := 862+8192*j
def z12 (j : Nat) := 4958+8192*j

theorem c58_0_0 (j : Nat) :
    Path (X (a58 j)) 58 (464713329510317+617673396283947*j) 30 870880752930316883
      "OEEEEEOOOOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEOEEEOOOOOOOEOEEEO" := by
  have book : Path 650559819671579285 58 464713329510317 30 870880752930316883
      "OEEEEEOOOOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEOEEEOOOOOOOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (a58 j)=650559819671579285+864691128455135232*j by
    unfold X a58; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) j

theorem c58_0_1 (j : Nat) :
    Path (X (b58 j)) 26 (464713329510317+617673396283947*j) 12 23932997
      "OOEOEOOEOEEOEEEOEOEOOEEOEE" := by
  have book : Path 58682682798457451 26 464713329510317 12 23932997
      "OOEOEOOEOEEOEEEOEOEOOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (b58 j)=58682682798457451+77998046721343488*j by
    unfold X b58; omega]
  exact liftAffine (z:=1162261467) book (by decide) (by decide) j

theorem c58_1_0 (j : Nat) :
    Path (Y (b58 j)) 24 (206539257560141+274521509459532*j) 8 4510235
      "OEEEOEEEEEOEOEOEOEOEEOEE" := by
  have book : Path 528144145186117061 24 206539257560141 8 4510235
      "OEEEOEEEEEOEOEOEOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (b58 j)=528144145186117061+701982420492091392*j by
    unfold Y b58; omega]
  exact liftAffine (z:=41841412812) book (by decide) (by decide) j

theorem c58_1_1 (j : Nat) :
    Path (Y (a58 j)) 56 (206539257560141+274521509459532*j) 26 104765843709259433
      "OOOOOOEEOEEOOEEOEEOEEEEEEEOEOEEOEOEOOOEEOOEOEEEEOOOOEEEO" := by
  have book : Path 5855038377044213567 56 206539257560141 26 104765843709259433
      "OOOOOOEEOEEOOEEOEEOEEEEEEEOEOEEOEOEOOOEEOOEOEEEEOOOOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (a58 j)=5855038377044213567+7782220156096217088*j by
    unfold Y a58; omega]
  exact liftAffine (z:=108) book (by decide) (by decide) j

theorem h13_0_0 (j : Nat) :
    Path (X (a13 j)) 66 (74873597005794701+711559752519106944*j) 28 40741752315340342523
      "OEEEEEOEOEEOEOOOOEOEOEOOEEEEEOEEEOEOOEEOOEOEEOEEEOEOEOEOEOEOEEOOEE" := by
  have book : Path 241497855883977808808981 66 74873597005794701 28 40741752315340342523
      "OEEEEEOEOEEOEOOOOEOEOEOOEEEEEOEEEOEOOEEOOEOEEOEEEOEOEOEOEOEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (a13 j)=241497855883977808808981+2295070110674647573856256*j by
    unfold X a13; omega]
  exact liftAffine (z:=31104) book (by decide) (by decide) j

theorem h13_0_1 (j : Nat) :
    Path (X (b13_1 j)) 16 (74873597005794701+711559752519106944*j) 5 58109
      "OEOEEEOEEEEEEOEO" := by
  have book : Path 20193070178484615089 16 74873597005794701 5 58109
      "OEOEEEOEEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (b13_1 j)=20193070178484615089+191904444202025484288*j by
    unfold X b13_1; omega]
  exact liftAffine (z:=2928229434235008) book (by decide) (by decide) j

theorem h13_1_0 (j : Nat) :
    Path (Y (b13_1 j)) 18 (4548571018102028033+43227254965535746848*j) 8 279269
      "OOEOOEEEEEEOOEOEEO" := by
  have book : Path 181737631606361535803 18 4548571018102028033 8 279269
      "OOEOOEEEEEEOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (b13_1 j)=181737631606361535803+1727139997818229358592*j by
    unfold Y b13_1; omega]
  exact liftAffine (z:=6588516227028768) book (by decide) (by decide) j

theorem h13_1_1 (j : Nat) :
    Path (X (b13_2 j)) 25 (4548571018102028033+43227254965535746848*j) 12 2055697
      "OOOOOEEOOEOEOEEEOOOEEEEEE" := by
  have book : Path 287190331427336747999 25 4548571018102028033 12 2055697
      "OOOOOEEOOEOEOEEEOOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (b13_2 j)=287190331427336747999+2729307650873251332096*j by
    unfold X b13_2; omega]
  exact liftAffine (z:=81339706506528) book (by decide) (by decide) j

theorem h13_2_0 (j : Nat) :
    Path (Y (b13_2 j)) 30 (426428532947065130+4052555153018976267*j) 11 2052633149
      "OEOOEEEEOEEEEEOEOEOEEOEEEEOEOO" := by
  have book : Path 2584712982846030731993 30 426428532947065130 11 2052633149
      "OEOOEEEEOEEEEEOEOEOEEOEEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (b13_2 j)=2584712982846030731993+24563768857859261988864*j by
    unfold Y b13_2; omega]
  exact liftAffine (z:=22876792454961) book (by decide) (by decide) j

theorem h13_2_1 (j : Nat) :
    Path (X (b13_3 j)) 28 (426428532947065130+4052555153018976267*j) 10 28587431
      "OEOEEEOOOEEEEEEEOOEOEOEOEEEE" := by
  have book : Path 1938534737134523057201 28 426428532947065130 10 28587431
      "OEOEEEOOOEEEEEEEOOEOEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (b13_3 j)=1938534737134523057201+18422826643394446491648*j by
    unfold X b13_3; omega]
  exact liftAffine (z:=68630377364883) book (by decide) (by decide) j

theorem h13_3_0 (j : Nat) :
    Path (Y (b13_3 j)) 27 (621732801036820959386+5908625413101667397286*j) 14 161141149
      "OOEOOEEOEOEOOOOEEEEEOOEOEEO" := by
  have book : Path 17446812634210707514811 27 621732801036820959386 14 161141149
      "OOEOOEEOEOEOOOOEEEEEOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (b13_3 j)=17446812634210707514811+165805439790550018424832*j by
    unfold Y b13_3; omega]
  exact liftAffine (z:=1235346792567894) book (by decide) (by decide) j

theorem h13_3_1 (j : Nat) :
    Path (Y (a13 j)) 72 (621732801036820959386+5908625413101667397286*j) 38 5927484912834604697
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEEEEEEEEEE" := by
  have book : Path 2173480702955800279280831 72 621732801036820959386 38 5927484912834604697
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a13 j)=2173480702955800279280831+20655630996071828164706304*j by
    unfold Y a13; omega]
  exact liftAffine (z:=4374) book (by decide) (by decide) j

theorem h12_0_0 (j : Nat) :
    Path (X (a12 j)) 66 (430653473265348173+711559752519106944*j) 28 40741752315340342523
      "OEEEEEOEOEEOEOOOOEOEOEOOEEEEEOEEEOEOOEEOOEOEEOEEEOEOEOEOEOEOEEOOEE" := by
  have book : Path 1389032911221301595737109 66 430653473265348173 28 40741752315340342523
      "OEEEEEOEOEEOEOOOOEOEOEOOEEEEEOEEEOEOOEEOOEOEEOEEEOEOEOEOEOEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (a12 j)=1389032911221301595737109+2295070110674647573856256*j by
    unfold X a12; omega]
  exact liftAffine (z:=31104) book (by decide) (by decide) j

theorem h12_0_1 (j : Nat) :
    Path (X (b12_1 j)) 16 (430653473265348173+711559752519106944*j) 5 58109
      "OEOEEEOEEEEEEOEO" := by
  have book : Path 116145292279497357233 16 430653473265348173 5 58109
      "OEOEEEOEEEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (b12_1 j)=116145292279497357233+191904444202025484288*j by
    unfold X b12_1; omega]
  exact liftAffine (z:=2928229434235008) book (by decide) (by decide) j

theorem h12_1_0 (j : Nat) :
    Path (Y (b12_1 j)) 18 (26162198500869901457+43227254965535746848*j) 8 279269
      "OOEOOEEEEEEOOEOEEO" := by
  have book : Path 1045307630515476215099 18 26162198500869901457 8 279269
      "OOEOOEEEEEEOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (b12_1 j)=1045307630515476215099+1727139997818229358592*j by
    unfold Y b12_1; omega]
  exact liftAffine (z:=6588516227028768) book (by decide) (by decide) j

theorem h12_1_1 (j : Nat) :
    Path (X (b12_2 j)) 25 (26162198500869901457+43227254965535746848*j) 12 2055697
      "OOOOOEEOOEOEOEEEOOOEEEEEE" := by
  have book : Path 1651844156863962414047 25 26162198500869901457 12 2055697
      "OOOOOEEOOEOEOEEEOOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (b12_2 j)=1651844156863962414047+2729307650873251332096*j by
    unfold X b12_2; omega]
  exact liftAffine (z:=81339706506528) book (by decide) (by decide) j

theorem h12_2_0 (j : Nat) :
    Path (Y (b12_2 j)) 30 (817568703152184421+1350851717672992089*j) 10 505254079
      "OEOOEEEEOEEEEEOEOEOEEOEEEEOEOE" := by
  have book : Path 14866597411775661726425 30 817568703152184421 10 505254079
      "OEOOEEEEOEEEEEOEOEOEEOEEEEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (b12_2 j)=14866597411775661726425+24563768857859261988864*j by
    unfold Y b12_2; omega]
  exact liftAffine (z:=22876792454961) book (by decide) (by decide) j

theorem h12_2_1 (j : Nat) :
    Path (X (b12_3 j)) 22 (817568703152184421+1350851717672992089*j) 11 2082751
      "OOEEOEOOEOEOOEEEOOOEEE" := by
  have book : Path 19357548713249559539 22 817568703152184421 11 2082751
      "OOEEOEOOEOEOOEEEOOOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (b12_3 j)=19357548713249559539+31984074033670914048*j by
    unfold X b12_3; omega]
  exact liftAffine (z:=7625597484987) book (by decide) (by decide) j

theorem h12_3_0 (j : Nat) :
    Path (Y (b12_3 j)) 13 (574204631020464230+948746336692142592*j) 3 4129
      "OEEOEEEEEEEEO" := by
  have book : Path 174217938419246035853 13 574204631020464230 3 4129
      "OEEOEEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (b12_3 j)=174217938419246035853+287856666303038226432*j by
    unfold Y b12_3; omega]
  exact liftAffine (z:=35138753210820096) book (by decide) (by decide) j

theorem h12_3_1 (j : Nat) :
    Path (X (b12_4 j)) 14 (574204631020464230+948746336692142592*j) 4 185
      "OOOEEEEOEEEEEE" := by
  have book : Path 116145292279497357335 14 574204631020464230 4 185
      "OOOEEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (b12_4 j)=116145292279497357335+191904444202025484288*j by
    unfold X b12_4; omega]
  exact liftAffine (z:=11712917736940032) book (by decide) (by decide) j

theorem h12_4_0 (j : Nat) :
    Path (Y (b12_4 j)) 23 (7358118328369659791+12157665459056928801*j) 10 473095
      "OEOEEOOEOOEOOEOEOEEEEEE" := by
  have book : Path 1045307630515476216017 23 7358118328369659791 10 473095
      "OEOEEOOEOOEOOEOEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (b12_4 j)=1045307630515476216017+1727139997818229358592*j by
    unfold Y b12_4; omega]
  exact liftAffine (z:=205891132094649) book (by decide) (by decide) j

theorem h12_4_1 (j : Nat) :
    Path (X (b12_5 j)) 28 (7358118328369659791+12157665459056928801*j) 11 219980021
      "OEOEEEOOOEEEEEEEOOEOEOEOEEEO" := by
  have book : Path 11149948058831746303025 28 7358118328369659791 11 219980021
      "OEOEEEOOOEEEEEEEOOEOEOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (b12_5 j)=11149948058831746303025+18422826643394446491648*j by
    unfold X b12_5; omega]
  exact liftAffine (z:=68630377364883) book (by decide) (by decide) j

theorem h12_5_0 (j : Nat) :
    Path (Y (b12_5 j)) 27 (3576045507587654658029+5908625413101667397286*j) 14 161141149
      "OOEOOEEOEOEOOOOEEEEEOOEOEEO" := by
  have book : Path 100349532529485716727227 27 3576045507587654658029 14 161141149
      "OOEOOEEOEOEOOOOEEEEEOOEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (b12_5 j)=100349532529485716727227+165805439790550018424832*j by
    unfold Y b12_5; omega]
  exact liftAffine (z:=1235346792567894) book (by decide) (by decide) j

theorem h12_5_1 (j : Nat) :
    Path (Y (a12 j)) 72 (3576045507587654658029+5908625413101667397286*j) 38 5927484912834604697
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEEEEEEEEEE" := by
  have book : Path 12501296200991714361633983 72 3576045507587654658029 38 5927484912834604697
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a12 j)=12501296200991714361633983+20655630996071828164706304*j by
    unfold Y a12; omega]
  exact liftAffine (z:=4374) book (by decide) (by decide) j

theorem qPrefixX (z : Nat) :
    Path (X (aQ z)) 60 (2+617673396283947*z) 26 1964813580355933667
      "OEEEEEOEOEEOEOOOOEOEOEOOEEEEEOEEEOEOOEEOOEOEEOEEEOEOEOEOEOEO" := by
  have book : Path 134165 60 2 26 1964813580355933667
      "OEEEEEOEOEEOEOOOOEOEOEOOEEEEEOEEEOEOOEEOOEOEEOEEEOEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (aQ z)=134165+280159925619463815168*z by
    unfold X aQ; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) z

theorem qPrefixY (z : Nat) :
    Path (Y (aQ z)) 60 (1414790+2954312706550833698643*z) 38 5927484912834604697
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEO" := by
  have book : Path 1207487 60 1414790 38 5927484912834604697
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (aQ z)=1207487+2521439330575174336512*z by
    unfold Y aQ; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) z

-- The remaining logical lemmas are added below this generated block.

def Removed58 (i : Nat) : Prop := ∃ s, s%27≠4 ∧ i=a58 s
def RemovedQ12 (i : Nat) : Prop :=
  (∃ j, i=a13 j) ∨ (∃ j, i=a12 j)

def PriorFresh (i : Nat) : Prop :=
  i%2=1 ∧ Eligible0 i ∧ i%32≠15 ∧ ¬Base0Direct27.Direct i ∧
  ¬Excluded i ∧ i%128≠103 ∧ ¬Base0K1FirstCut.Retired i ∧
  ¬Base0K1Q0.Removed i ∧ ¬Base0K1Q3.Removed i ∧ ¬Base0K1Q6.Removed i ∧
  ¬Base0K1Direct17.Removed i ∧ ¬Base0K1L15.Removed i ∧
  ¬Base0K1L15Odds.Removed i ∧ ¬Base0K1L15Even24.Removed i ∧
  ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed i ∧
  ¬Base0K1L15Even12.Removed i ∧
  ¬CollatzResidualBase0Rank0K1L15Exit147.Removed i ∧
  ¬Base0K1Q9.Removed i ∧ ¬Base0Reserve15.Removed i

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
    ¬Removed58 i → ¬RemovedQ12 i → Transfer i

theorem removed58Phase {i : Nat} (hit : Removed58 i) : i%32=17 := by
  rcases hit with ⟨s,_,rfl⟩
  unfold a58
  omega

theorem removedQ12Phase {i : Nat} (hit : RemovedQ12 i) : i%32=17 := by
  rcases hit with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · unfold a13; omega
  · unfold a12; omega

theorem disjoint (h58 : Removed58 i) (hQ : RemovedQ12 i) : False := by
  rcases h58 with ⟨s,_,eq58⟩
  rcases hQ with ⟨j,eqQ⟩ | ⟨j,eqQ⟩
  · unfold a58 at eq58
    unfold a13 at eqQ
    omega
  · unfold a58 at eq58
    unfold a12 at eqQ
    omega

private theorem sourceEligible (i : Nat)
    (phase : i%128=35 ∨ i%128=101 ∨ i%128=31 ∨
      i%128=123 ∨ i%128=7)
    (ternary : i%3≠2) : Eligible0 i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    omega
  · rintro ⟨m,hm⟩
    omega
  · rintro (⟨c,_,_,entry,_,_⟩ | ⟨c,k,d,entry,book,_⟩)
    · omega
    · have only101 : i%128=101 := by omega
      have modular : (81*c+25)%32=2 := by omega
      rw [Nat.mul_assoc] at book
      omega

private theorem sourceNotHigh {i q' : Nat} (eq : i=Base0K1L15.a q')
    (phase : i%32≠17) : False := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
  omega

theorem sourceTransfer (rem : Remaining0) (i : Nat)
    (phase : i%128=35 ∨ i%128=101 ∨ i%128=31 ∨
      i%128=123 ∨ i%128=7)
    (ternary : i%3≠2) : Transfer i := by
  have odd : i%2=1 := by omega
  have no15 : i%32≠15 := by omega
  have no17 : i%32≠17 := by omega
  have no103 : i%128≠103 := by omega
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer _ direct
  · refine rem i odd (sourceEligible i phase ternary) no15 direct ?_ no103
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro hit
      have ph := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
      omega
    · intro hit
      have ph := Base0K1FirstCut.retired_phase hit
      omega
    · intro hit
      have ph := Base0K1Q0.removed_phase hit
      omega
    · intro hit
      have ph := Base0K1Q3.removed_phase hit
      omega
    · intro hit
      have ph := Base0K1Q6.removed_phase hit
      omega
    · intro hit
      have ph := Base0K1L15.direct17_phase hit
      omega
    · intro hit
      have ph := Base0K1L15.removed_phase hit
      omega
    · intro hit
      have ph := Base0K1L15Odds.removed_phase hit
      omega
    · rintro ⟨q',n,d,t,h,δ,eq,_⟩
      exact sourceNotHigh eq no17
    · rintro ⟨q',n,d,t,h,δ,eq,_⟩
      exact sourceNotHigh eq no17
    · rintro ⟨q',n,d,t,h,δ,eq,_⟩
      exact sourceNotHigh eq no17
    · rintro ⟨q',n,d,t,h,δ,eq,_⟩
      exact sourceNotHigh eq no17
    · intro hit
      have ph := Base0K1Q9.removedPhase hit
      omega
    · intro hit
      have ph := Base0Reserve15.removedPhase hit
      omega
    · intro hit
      have ph := removed58Phase hit
      omega
    · intro hit
      have ph := removedQ12Phase hit
      omega

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

theorem b58Price (s : Nat) : 10*b58 s<a58 s := by
  unfold b58 a58
  omega

theorem h13Prices (j : Nat) :
    b13_1 j<a13 j ∧ b13_2 j<a13 j ∧ b13_3 j<a13 j := by
  unfold b13_1 b13_2 b13_3 a13
  omega

theorem h12Prices (j : Nat) :
    b12_1 j<a12 j ∧ b12_2 j<a12 j ∧ b12_3 j<a12 j ∧
    b12_4 j<a12 j ∧ b12_5 j<a12 j := by
  unfold b12_1 b12_2 b12_3 b12_4 b12_5 a12
  omega

theorem sourcesPositive (s j : Nat) :
    0<b58 s ∧ 0<b13_1 j ∧ 0<b13_2 j ∧ 0<b13_3 j ∧
    0<b12_1 j ∧ 0<b12_2 j ∧ 0<b12_3 j ∧ 0<b12_4 j ∧ 0<b12_5 j := by
  unfold b58 b13_1 b13_2 b13_3 b12_1 b12_2 b12_3 b12_4 b12_5
  omega

theorem pay58 (rem : Remaining0) (s : Nat) : Transfer (b58 s) :=
  sourceTransfer rem _ (by unfold b58; omega) (by unfold b58; omega)

theorem pay13_1 (rem : Remaining0) (j : Nat) : Transfer (b13_1 j) :=
  sourceTransfer rem _ (by unfold b13_1; omega) (by unfold b13_1; omega)
theorem pay13_2 (rem : Remaining0) (j : Nat) : Transfer (b13_2 j) :=
  sourceTransfer rem _ (by unfold b13_2; omega) (by unfold b13_2; omega)
theorem pay13_3 (rem : Remaining0) (j : Nat) : Transfer (b13_3 j) :=
  sourceTransfer rem _ (by unfold b13_3; omega) (by unfold b13_3; omega)

theorem pay12_1 (rem : Remaining0) (j : Nat) : Transfer (b12_1 j) :=
  sourceTransfer rem _ (by unfold b12_1; omega) (by unfold b12_1; omega)
theorem pay12_2 (rem : Remaining0) (j : Nat) : Transfer (b12_2 j) :=
  sourceTransfer rem _ (by unfold b12_2; omega) (by unfold b12_2; omega)
theorem pay12_3 (rem : Remaining0) (j : Nat) : Transfer (b12_3 j) :=
  sourceTransfer rem _ (by unfold b12_3; omega) (by unfold b12_3; omega)
theorem pay12_4 (rem : Remaining0) (j : Nat) : Transfer (b12_4 j) :=
  sourceTransfer rem _ (by unfold b12_4; omega) (by unfold b12_4; omega)
theorem pay12_5 (rem : Remaining0) (j : Nat) : Transfer (b12_5 j) :=
  sourceTransfer rem _ (by unfold b12_5; omega) (by unfold b12_5; omega)

theorem transfer58 (rem : Remaining0) (s : Nat) : Transfer (a58 s) := by
  intro hx
  have hbX : Converges (X (b58 s)) :=
    (meeting (c58_0_0 s) (c58_0_1 s)).mp hx
  have hbY := pay58 rem s hbX
  exact (meeting (c58_1_0 s) (c58_1_1 s)).mp hbY

theorem transfer13 (rem : Remaining0) (j : Nat) : Transfer (a13 j) := by
  intro hx
  have h1x := (meeting (h13_0_0 j) (h13_0_1 j)).mp hx
  have h1y := pay13_1 rem j h1x
  have h2x := (meeting (h13_1_0 j) (h13_1_1 j)).mp h1y
  have h2y := pay13_2 rem j h2x
  have h3x := (meeting (h13_2_0 j) (h13_2_1 j)).mp h2y
  have h3y := pay13_3 rem j h3x
  exact (meeting (h13_3_0 j) (h13_3_1 j)).mp h3y

theorem transfer12 (rem : Remaining0) (j : Nat) : Transfer (a12 j) := by
  intro hx
  have h1x := (meeting (h12_0_0 j) (h12_0_1 j)).mp hx
  have h1y := pay12_1 rem j h1x
  have h2x := (meeting (h12_1_0 j) (h12_1_1 j)).mp h1y
  have h2y := pay12_2 rem j h2x
  have h3x := (meeting (h12_2_0 j) (h12_2_1 j)).mp h2y
  have h3y := pay12_3 rem j h3x
  have h4x := (meeting (h12_3_0 j) (h12_3_1 j)).mp h3y
  have h4y := pay12_4 rem j h4x
  have h5x := (meeting (h12_4_0 j) (h12_4_1 j)).mp h4y
  have h5y := pay12_5 rem j h5x
  exact (meeting (h12_5_0 j) (h12_5_1 j)).mp h5y

theorem restore (rem : Remaining0) : Base0Reserve15.Remaining0 := by
  intro i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
    noDirect17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve15
  by_cases hit58 : Removed58 i
  · rcases hit58 with ⟨s,_,rfl⟩
    exact transfer58 rem s
  · by_cases hitQ : RemovedQ12 i
    · rcases hitQ with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · exact transfer13 rem j
      · exact transfer12 rem j
    · exact rem i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
        noDirect17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve15
        hit58 hitQ

theorem a13FromQ (j : Nat) : a13 j=aQ (z13 j) := by
  unfold a13 aQ z13
  omega

theorem a12FromQ (j : Nat) : a12 j=aQ (z12 j) := by
  unfold a12 aQ z12
  omega

def V (z : Nat) := 1414790+2954312706550833698643*z

theorem reserve12_iff (z : Nat) :
    4096 ∣ V z ↔ ∃ n, z=862+4096*n := by
  constructor
  · rintro ⟨k,h⟩
    have phase : z%4096=862 := by
      unfold V at h
      omega
    refine ⟨z/4096, ?_⟩
    omega
  · rintro ⟨n,rfl⟩
    refine ⟨?_, ?_⟩
    · exact 621732801036820959386+2954312706550833698643*n
    · unfold V
      omega

theorem reserve12_cases (z : Nat) (high : 4096 ∣ V z) :
    (∃ j, z=z13 j) ∨ (∃ j, z=z12 j) := by
  obtain ⟨n,eq⟩ := (reserve12_iff z).mp high
  by_cases even : n%2=0
  · left
    refine ⟨n/2, ?_⟩
    unfold z13
    omega
  · right
    refine ⟨n/2, ?_⟩
    unfold z12
    omega

theorem removedQ12_of_high (z : Nat) (high : 4096 ∣ V z) :
    RemovedQ12 (aQ z) := by
  rcases reserve12_cases z high with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact Or.inl ⟨j,(a13FromQ j).symm⟩
  · exact Or.inr ⟨j,(a12FromQ j).symm⟩

theorem transferRemovedQ12 (rem : Remaining0) {i : Nat}
    (hit : RemovedQ12 i) : Transfer i := by
  rcases hit with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact transfer13 rem j
  · exact transfer12 rem j

theorem transferQ12 (rem : Remaining0) (z : Nat)
    (high : 4096 ∣ V z) : Transfer (aQ z) :=
  transferRemovedQ12 rem (removedQ12_of_high z high)

theorem overlapK1 (s : Nat) :
    (∃ q, a58 s=Base0K1FirstCut.a q) ↔ s%27=4 := by
  constructor
  · rintro ⟨q,eq⟩
    unfold a58 Base0K1FirstCut.a at eq
    have aux : s+27*(501975169499668+667199944795629*s)=
        4+27*(8*q) := by omega
    have modEq := congrArg (fun x : Nat => x%27) aux
    simpa [Nat.add_mod, Nat.mul_mod] using modEq
  · intro phase
    refine ⟨396346868585273+2251799813685248*(s/27), ?_⟩
    have form : s=4+27*(s/27) := by omega
    rw [form]
    unfold a58 Base0K1FirstCut.a
    omega

theorem aQIndex (z : Nat) : aQ z=Base0K1FirstCut.a (qQ z) := by
  unfold aQ qQ Base0K1FirstCut.a
  omega

private theorem noHighQ (z q' n d : Nat)
    (eq : aQ z=Base0K1L15.a q')
    (entry : 687+729*q'=2^(18+n)*d) : False := by
  have same : q'=qQ z := by
    rw [aQIndex] at eq
    unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
    omega
  have ph := Base0K1Direct17.qPhase2 entry
  rw [same] at ph
  unfold qQ at ph
  omega

theorem priorFreshQ (z : Nat) : PriorFresh (aQ z) := by
  unfold PriorFresh
  refine ⟨by unfold aQ; omega, ?_, by unfold aQ; omega, ?_, ?_,
    by unfold aQ; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [aQIndex]
    exact Base0K1FirstCut.aEligible _
  · rw [aQIndex]
    exact Base0K1FirstCut.aNotDirect _
  · intro hit
    have ph := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    unfold aQ at ph
    omega
  · rintro ⟨q',nonzero,eq⟩
    have same : q'=qQ z := by
      rw [aQIndex] at eq
      unfold Base0K1FirstCut.a at eq
      omega
    rw [same] at nonzero
    have three : (qQ z)%3=0 := by unfold qQ; omega
    exact nonzero three
  · rintro ⟨j,eq⟩
    have same : qQ z=196608*j := by
      rw [aQIndex] at eq
      unfold Base0K1Q0.a Base0K1FirstCut.a at eq
      omega
    unfold qQ at same
    omega
  · rintro ⟨j,eq⟩
    have same : qQ z=Base0K1Q3.q j := by
      rw [aQIndex,Base0K1Q3.a_old_index] at eq
      unfold Base0K1FirstCut.a at eq
      omega
    have ph := Base0K1Q3.q_phase j
    unfold qQ at same
    omega
  · rintro ⟨j,eq⟩
    have same : qQ z=Base0K1Q6.q j := by
      rw [aQIndex,Base0K1Q6.a_old_index] at eq
      unfold Base0K1FirstCut.a at eq
      omega
    have ph := Base0K1Q6.q_phase j
    unfold qQ at same
    omega
  · rintro ⟨q',n,d,M,eq,good⟩
    exact noHighQ z q' n d eq good.2.2.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact noHighQ z q' n d eq good.1.2.2.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact noHighQ z q' n d eq good.1.2.2.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact noHighQ z q' n d eq good.1.2.2.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact noHighQ z q' n d eq good.1.2.2.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact noHighQ z q' n d eq good.1.2.2.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact noHighQ z q' n d eq good.1.2.2.1
  · rintro ⟨j,eq⟩
    have same : qQ z=Base0K1Q9.q j := by
      rw [aQIndex,Base0K1Q9.aOldIndex] at eq
      unfold Base0K1FirstCut.a at eq
      omega
    have ph := Base0K1Q9.qPhase j
    unfold qQ at same
    omega
  · rintro ⟨j,eq⟩
    have same : qQ z=Base0Reserve15.q j := by
      rw [aQIndex,Base0Reserve15.aIndex] at eq
      unfold Base0K1FirstCut.a at eq
      omega
    unfold qQ Base0Reserve15.q at same
    omega

theorem fresh13 (j : Nat) :
    PriorFresh (a13 j) ∧ ¬Removed58 (a13 j) ∧ RemovedQ12 (a13 j) := by
  refine ⟨?_, ?_, Or.inl ⟨j,rfl⟩⟩
  · rw [a13FromQ]
    exact priorFreshQ (z13 j)
  · intro hit
    exact disjoint hit (Or.inl ⟨j,rfl⟩)

theorem fresh12 (j : Nat) :
    PriorFresh (a12 j) ∧ ¬Removed58 (a12 j) ∧ RemovedQ12 (a12 j) := by
  refine ⟨?_, ?_, Or.inr ⟨j,rfl⟩⟩
  · rw [a12FromQ]
    exact priorFreshQ (z12 j)
  · intro hit
    exact disjoint hit (Or.inr ⟨j,rfl⟩)

private theorem noPrefix17 {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (phase : i%32=17) : False := by
  cases pre <;> omega

private theorem a58NotDirect (s : Nat) : ¬Base0Direct27.Direct (a58 s) := by
  rintro ⟨u,rev,h,c,pre,entry,odd,phase⟩
  exact noPrefix17 pre (by unfold a58; omega)

private theorem a58Eligible2 : Eligible0 (a58 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold a58 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold a58 at hm
    omega
  · rintro (⟨c,_,_,entry,_,_⟩ | ⟨c,k,d,entry,book,_⟩)
    · unfold a58 at entry
      omega
    · have modular : (81*c+25)%32=5 := by
        unfold a58 at entry
        omega
      rw [Nat.mul_assoc] at book
      omega

private theorem a58NotK1 (q' : Nat) : a58 2 ≠ Base0K1FirstCut.a q' := by
  intro eq
  have ph := (overlapK1 2).mp ⟨q',eq⟩
  omega

theorem priorFresh58_2 : PriorFresh (a58 2) := by
  unfold PriorFresh
  refine ⟨by unfold a58; omega, a58Eligible2, by unfold a58; omega,
    a58NotDirect 2, ?_, by unfold a58; omega, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hit
    have ph := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    unfold a58 at ph
    omega
  · rintro ⟨q',_,eq⟩
    exact a58NotK1 q' eq
  · rintro ⟨j,eq⟩
    rw [Base0K1Q0.a_old_index] at eq
    exact a58NotK1 _ eq
  · rintro ⟨j,eq⟩
    rw [Base0K1Q3.a_old_index] at eq
    exact a58NotK1 _ eq
  · rintro ⟨j,eq⟩
    rw [Base0K1Q6.a_old_index] at eq
    exact a58NotK1 _ eq
  · rintro ⟨q',n,d,M,eq,_⟩
    exact a58NotK1 q' eq
  · rintro ⟨q',n,d,t,h,δ,eq,_⟩
    exact a58NotK1 q' eq
  · rintro ⟨q',n,d,t,h,δ,eq,_⟩
    exact a58NotK1 q' eq
  · rintro ⟨q',n,d,t,h,δ,eq,_⟩
    exact a58NotK1 q' eq
  · rintro ⟨q',n,d,t,h,δ,eq,_⟩
    exact a58NotK1 q' eq
  · rintro ⟨q',n,d,t,h,δ,eq,_⟩
    exact a58NotK1 q' eq
  · rintro ⟨q',n,d,t,h,δ,eq,_⟩
    exact a58NotK1 q' eq
  · rintro ⟨j,eq⟩
    rw [Base0K1Q9.aOldIndex] at eq
    exact a58NotK1 _ eq
  · rintro ⟨j,eq⟩
    rw [Base0Reserve15.aIndex] at eq
    exact a58NotK1 _ eq

theorem fresh58_2 :
    PriorFresh (a58 2) ∧ Removed58 (a58 2) ∧ ¬RemovedQ12 (a58 2) := by
  have hit : Removed58 (a58 2) := ⟨2,by decide,rfl⟩
  exact ⟨priorFresh58_2,hit,fun other => disjoint hit other⟩

end Base0Corte58Q12
