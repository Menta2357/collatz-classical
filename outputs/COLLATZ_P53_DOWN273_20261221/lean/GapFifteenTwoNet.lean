import GapFifteenPriorCoverage
namespace GapFifteenTwoNet
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live)
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

structure Book where
  a : Nat
  d : Nat
  q : Nat
  s : Nat
  k : Nat
  odd : s%2=1
  Xpath : ∀ t, TerrasClock.orbit (X (a+d*t)) k = 496+3072*(q+s*t)
  Ypath : ∀ t, TerrasClock.orbit (Y (a+d*t)) k = 503+3072*(q+s*t)

def cut (r : Book) (n : Nat) : Prop := ∃ t, n=r.a+r.d*t ∧ GapFifteenNetCandidate.Meets (r.q+r.s*t)

theorem close (r : Book) {n : Nat} (hc : cut r n) : Transfer n := by
  obtain ⟨t,rfl,h,eq⟩ := hc
  apply GapSevenPort.via (k:=r.k) (u:=7+48*(r.q+r.s*t))
  · rw [r.Xpath t]; omega
  · rw [r.Ypath t]; omega
  rw [show 1+2*(7+48*(r.q+r.s*t))=15+96*(r.q+r.s*t) by omega]
  exact GapFifteenControl.fromMeet _ h eq

theorem each (r : Book) (h : Nat) : ∃ t H, ∀ z, let s := t+2^H*z
    (121+729*(r.q+r.s*s))%2^(h+1)=2^h ∧ cut r (r.a+r.d*s) := by
  obtain ⟨t,H,e⟩ := GapFifteenExact.selectExact h r.q r.s r.odd
  exact ⟨t,H,fun z => ⟨(e z).1,_,rfl,H,(e z).2⟩⟩
private theorem b30_X_0 (t : Nat) : TerrasClock.orbit (899644524702370016136224926485755+1095250118597190202893151569444864*t) 64 = 2440029819401260054398912954368+2970554341965274237297521328128*t := by
  have book : Path 899644524702370016136224926485755 64 2440029819401260054398912954368 35 537106617863984903 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  exact (liftAffine (z:=59373627899904) book (by decide) (by decide) t).1
private theorem b30_X_64 (t : Nat) : TerrasClock.orbit (2440029819401260054398912954368+2970554341965274237297521328128*t) 31 = 1136227426771661292016+1383272158897143899136*t := by
  have book : Path 2440029819401260054398912954368 31 1136227426771661292016 0 0 "EEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  exact (liftAffine (z:=1383272158897143899136) book (by decide) (by decide) t).1
private theorem b30_X (t : Nat) : TerrasClock.orbit (X (299881508234123338712074975495251+365083372865730067631050523148288*t)) 95 = 496+3072*(369865698818900160+450283905890997363*t) := by
  rw [show X (299881508234123338712074975495251+365083372865730067631050523148288*t)=899644524702370016136224926485755+1095250118597190202893151569444864*t by unfold X; omega]
  rw [show 95=64+31 by decide,TerrasClock.orbit_add,b30_X_0 t]
  rw [b30_X_64 t]
  omega
private theorem b30_Y_0 (t : Nat) : TerrasClock.orbit (8096800722321330145226024338371797+9857251067374711826038364125003776*t) 64 = 6298143460867037557223+7667519984894950244352*t := by
  have book : Path 8096800722321330145226024338371797 64 6298143460867037557223 15 85095638105825546489 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOEOEEOOEEEOOEEEEOOOO" := by unfold Path; decide +kernel
  exact (liftAffine (z:=534362651099136) book (by decide) (by decide) t).1
private theorem b30_Y_64 (t : Nat) : TerrasClock.orbit (6298143460867037557223+7667519984894950244352*t) 31 = 1136227426771661292023+1383272158897143899136*t := by
  have book : Path 6298143460867037557223 31 1136227426771661292023 18 13245197857 "OOOEOOOEEOOOOEOEEOEEEEOEEOEOOOO" := by unfold Path; decide +kernel
  exact (liftAffine (z:=3570467226624) book (by decide) (by decide) t).1
private theorem b30_Y (t : Nat) : TerrasClock.orbit (Y (299881508234123338712074975495251+365083372865730067631050523148288*t)) 95 = 503+3072*(369865698818900160+450283905890997363*t) := by
  rw [show Y (299881508234123338712074975495251+365083372865730067631050523148288*t)=8096800722321330145226024338371797+9857251067374711826038364125003776*t by unfold Y; omega]
  rw [show 95=64+31 by decide,TerrasClock.orbit_add,b30_Y_0 t]
  rw [b30_Y_64 t]
  omega
def r30 : Book := ⟨299881508234123338712074975495251,365083372865730067631050523148288,369865698818900160,450283905890997363,95,by decide,b30_X,b30_Y⟩
theorem every30 (h : Nat) : ∃ t H, ∀ z, let s := t+2^H*z
    (121+729*(r30.q+r30.s*s))%2^(h+1)=2^h ∧ cut r30 (r30.a+r30.d*s) :=
  each r30 h
#print axioms every30
private theorem b32_X_0 (t : Nat) : TerrasClock.orbit (1152138768834866941906636270882043+4381000474388760811572606277779456*t) 64 = 28123637585387864404104971288576+106939956310749872542710767812608*t := by
  have book : Path 1152138768834866941906636270882043 64 28123637585387864404104971288576 37 4834047521706086207 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  exact (liftAffine (z:=237494511599616) book (by decide) (by decide) t).1
private theorem b32_X_64 (t : Nat) : TerrasClock.orbit (28123637585387864404104971288576+106939956310749872542710767812608*t) 33 = 3274022320447008172528+12449449430074295092224*t := by
  have book : Path 28123637585387864404104971288576 33 3274022320447008172528 0 0 "EEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  exact (liftAffine (z:=12449449430074295092224) book (by decide) (by decide) t).1
private theorem b32_X (t : Nat) : TerrasClock.orbit (X (384046256278288980635545423627347+1460333491462920270524202092593152*t)) 97 = 496+3072*(1065762474103843806+4052555153018976267*t) := by
  rw [show X (384046256278288980635545423627347+1460333491462920270524202092593152*t)=1152138768834866941906636270882043+4381000474388760811572606277779456*t by unfold X; omega]
  rw [show 97=64+33 by decide,TerrasClock.orbit_add,b32_X_0 t]
  rw [b32_X_64 t]
  omega
private theorem b32_Y_0 (t : Nat) : TerrasClock.orbit (10369248919513802477159726437938389+39429004269498847304153456500015104*t) 64 = 24197341462226988210143+92010239818739402932224*t := by
  have book : Path 10369248919513802477159726437938389 64 24197341462226988210143 16 119609765501266768619 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOEOOOEOOEEEEOEOOOO" := by unfold Path; decide +kernel
  exact (liftAffine (z:=2137450604396544) book (by decide) (by decide) t).1
private theorem b32_Y_64 (t : Nat) : TerrasClock.orbit (24197341462226988210143+92010239818739402932224*t) 33 = 3274022320447008172535+12449449430074295092224*t := by
  have book : Path 24197341462226988210143 33 3274022320447008172535 19 52593370939 "OOOOOEEOOEEOOOOEOEEOEEEEOEEOEOOOO" := by unfold Path; decide +kernel
  exact (liftAffine (z:=10711401679872) book (by decide) (by decide) t).1
private theorem b32_Y (t : Nat) : TerrasClock.orbit (Y (384046256278288980635545423627347+1460333491462920270524202092593152*t)) 97 = 503+3072*(1065762474103843806+4052555153018976267*t) := by
  rw [show Y (384046256278288980635545423627347+1460333491462920270524202092593152*t)=10369248919513802477159726437938389+39429004269498847304153456500015104*t by unfold Y; omega]
  rw [show 97=64+33 by decide,TerrasClock.orbit_add,b32_Y_0 t]
  rw [b32_Y_64 t]
  omega
def r32 : Book := ⟨384046256278288980635545423627347,1460333491462920270524202092593152,1065762474103843806,4052555153018976267,97,by decide,b32_X,b32_Y⟩
theorem every32 (h : Nat) : ∃ t H, ∀ z, let s := t+2^H*z
    (121+729*(r32.q+r32.s*s))%2^(h+1)=2^h ∧ cut r32 (r32.a+r32.d*s) :=
  each r32 h
#print axioms every32
def Cut (n : Nat) : Prop := cut r30 n ∨ cut r32 n
theorem closeCut {n : Nat} (h : Cut n) : Transfer n := h.elim (close r30) (close r32)

def Exterior : Prop :=
  ∀ j, Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 →
    ¬Phase829.Removed j → j%2048≠73 → ¬Phase1107GuardedCandidate.Cut j →
    ¬Joint73_1107_85.Cut85 j → ¬Phase1107AdaptiveNet.Cut j → ¬Phase85ShadowNet.Cut j →
    ¬Phase1107OvertakeNet.Cut j → ¬Phase1107Bridge85Net.Cut j →
    ¬Phase1107Reuse85Net.Cut j → ¬Phase1107Early412Net.Cut j → ¬Every1107Net.Cut j →
    ¬Every85Net.Cut j → ¬GapSevenPortNet.Cut j → ¬GapSevenUnion103.Cut j →
    ¬GapSeven205Union.Cut j → ¬GapSeven205PortEnvelope.Cut j →
    ¬GapFifteenNetCandidate.Cut j → ¬Cut j → Transfer j

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro h n hl ha h51 h1569 hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact h n hl ha h51 h1569 hr
  · intro ext
    apply GapFifteenNetCandidate.remaining_iff.mpr
    intro n hl ha h51 h1569 hr h73 w f fa sh ov br re ea en c85 cnew c103 c205 c205b cf
    by_cases h : Cut n
    · exact closeCut h
    · exact ext n hl ha h51 h1569 hr h73 w f fa sh ov br re ea en c85 cnew c103 c205 c205b cf h

#print axioms remaining_iff
end GapFifteenTwoNet
