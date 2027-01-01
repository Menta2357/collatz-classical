import LegacyConeBridge
import NexoPaletteHistoricalBridge63
import PhaseSeven
import P53Repair677
namespace NexoAnchor7H94
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
open NexoPaletteHistoricalBridge63 (Good payLeaf)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def O94 : Prog := ⟨1765475621522587023133774945439699404185683276950680919110653,1684996666696914987166688442938726917102321526408785780068975640576⟩
def J94 : Prog := ⟨271480846332397039192872749187847197777642878140423,259105430607779133817272869682281760819673998839091560448⟩
def t94 (v : Nat) := 132559006998240741793394897064378514539864686592+126516323538954655184215268399551641025231444745650176*v
def s94 (v : Nat) := 610831904247893338183963685672656194999696475815953+582987218867503051088863956785133961844266497387956011008*v
def K1 : Prog := ⟨39093241871865173643773675883049996479980574452221041,37311182007520195269687293234248573558033055832829184704512⟩
def L1 : Prog := ⟨7505902439398113339604545769545599324156270294826440011,7163746945443877491779960300975726123142346719903203463266304⟩
def L2 : Prog := ⟨60047219515184906716836366156364794593250162358611520093,57309975563551019934239682407805808985138773759225627706130432⟩
def L3 : Prog := ⟨180141658545554720150509098469094383779750487075834560277,171929926690653059802719047223417426955416321277676883118391296⟩
def K3 : Prog := ⟨1583276295810539532572833873263524857439213265314952187,1511102871304567908422335375987067229100338761229581980532736⟩
def K4 : Prog := ⟨10994974276462080087311346342107811509994536564687167,10493769939615054919599551222132411313196796952983208198144⟩
def K5 : Prog := ⟨5003934959598742226403030513030399549437513529884293093,4775831296962584994519973533983817415428231146602135642177536⟩
def K6 : Prog := ⟨78186483743730347287547351766099992959961148904442077,74622364015040390539374586468497147116066111665658369409024⟩
theorem anchorEq (v : Nat) : J94.at v = 7+2048*t94 v := by
  dsimp [J94,t94,Prog.at]; omega
theorem branchEq (v : Nat) : 109221+28311552*t94 v = 4773+6144*s94 v := by
  dsimp [t94,s94]; omega
theorem eqK1 (v : Nat) : K1.at v = 1137+294912*t94 v := by
  dsimp [K1,t94,Prog.at]; omega
theorem goodK1 : Good O94 K1 := by decide +kernel
theorem eqL1 (v : Nat) : L1.at v = 9547+12288*s94 v := by
  dsimp [L1,s94,Prog.at]; omega
theorem goodL1 : Good O94 L1 := by decide +kernel
theorem eqL2 (v : Nat) : L2.at v = 76381+98304*s94 v := by
  dsimp [L2,s94,Prog.at]; omega
theorem goodL2 : Good O94 L2 := by decide +kernel
theorem eqL3 (v : Nat) : L3.at v = 229141+294912*s94 v := by
  dsimp [L3,s94,Prog.at]; omega
theorem goodL3 : Good O94 L3 := by decide +kernel
theorem eqK3 (v : Nat) : K3.at v = 46075+11943936*t94 v := by
  dsimp [K3,t94,Prog.at]; omega
theorem goodK3 : Good O94 K3 := by decide +kernel
theorem eqK4 (v : Nat) : K4.at v = 319+82944*t94 v := by
  dsimp [K4,t94,Prog.at]; omega
theorem goodK4 : Good O94 K4 := by decide +kernel
theorem eqK5 (v : Nat) : K5.at v = 145381+37748736*t94 v := by
  dsimp [K5,t94,Prog.at]; omega
theorem goodK5 : Good O94 K5 := by decide +kernel
theorem eqK6 (v : Nat) : K6.at v = 2269+589824*t94 v := by
  dsimp [K6,t94,Prog.at]; omega
theorem goodK6 : Good O94 K6 := by decide +kernel
theorem anchorPay (v : Nat) (get : Rest28Triple.Get (O94.at v)) :
    Transfer (J94.at v) := by
  have P1 := payLeaf O94 K1 goodK1 v get
  have PL1 := payLeaf O94 L1 goodL1 v get
  have PL2 := payLeaf O94 L2 goodL2 v get
  have PL3 := payLeaf O94 L3 goodL3 v get
  have P3 := payLeaf O94 K3 goodK3 v get
  have P4 := payLeaf O94 K4 goodK4 v get
  have P5 := payLeaf O94 K5 goodK5 v get
  have P6 := payLeaf O94 K6 goodK6 v get
  rw [eqK1] at P1
  rw [eqL1] at PL1
  rw [eqL2] at PL2
  rw [eqL3] at PL3
  rw [eqK3] at P3
  rw [eqK4] at P4
  rw [eqK5] at P5
  rw [eqK6] at P6
  have P2 : Transfer (109221+28311552*t94 v) := by
    rw [branchEq]
    intro hx
    have x0 := (P53Three.meeting (P53Repair677.path2_0 (s94 v)) (P53Repair677.path2_1 (s94 v))).mp hx
    have y0 := PL1 x0
    have x1 := (P53Three.meeting (P53Repair677.path2_2 (s94 v)) (P53Repair677.path2_3 (s94 v))).mp y0
    have y1 := PL2 x1
    have x2 := (P53Three.meeting (P53Repair677.path2_4 (s94 v)) (P53Repair677.path2_5 (s94 v))).mp y1
    have y2 := PL3 x2
    exact (P53Three.meeting (P53Repair677.path2_6 (s94 v)) (P53Repair677.path2_7 (s94 v))).mp y2
  rw [anchorEq]
  intro hx
  have x0 := (P53Three.meeting (PhaseSeven.p00 (t94 v)) (PhaseSeven.p01 (t94 v))).mp hx
  have x1 := (P53Three.meeting (PhaseSeven.p02 (t94 v)) (PhaseSeven.p03 (t94 v))).mp (P1 x0)
  have x2 := (P53Three.meeting (PhaseSeven.p04 (t94 v)) (PhaseSeven.p05 (t94 v))).mp (P2 x1)
  have x3 := (P53Three.meeting (PhaseSeven.p06 (t94 v)) (PhaseSeven.p07 (t94 v))).mp (P3 x2)
  have x4 := (P53Three.meeting (PhaseSeven.p08 (t94 v)) (PhaseSeven.p09 (t94 v))).mp (P4 x3)
  have x5 := (P53Three.meeting (PhaseSeven.p10 (t94 v)) (PhaseSeven.p11 (t94 v))).mp (P5 x4)
  exact (P53Three.meeting (PhaseSeven.p12 (t94 v)) (PhaseSeven.p13 (t94 v))).mp (P6 x5)
theorem transferH94 (v : Nat)
    (get : NexoConeRestore.Cone newRank LiveNow R370Y58_7046.Updated Transfer (O94.at v)) :
    Transfer (O94.at v) := by
  have Hx := shift_meet (xp O94) 206 (xp J94) 26 (by decide +kernel) v
  have Hy := shift_meet (yp J94) 26 (yp O94) 206 (by decide +kernel) v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (anchorPay v (NexoLegacyConeBridge.getHistorical get) (Hx H))
end NexoAnchor7H94
#print axioms NexoAnchor7H94.anchorPay
#print axioms NexoAnchor7H94.transferH94
