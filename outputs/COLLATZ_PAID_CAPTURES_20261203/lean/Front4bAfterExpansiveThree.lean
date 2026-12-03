import Front4bRuptureThree

namespace CollatzCharacterBridge.Front4bAfterExpansiveThree

open A2SecondSwitchWordCompiler (ValWord compile_word)
open StagedCylinder (Segment compose offset shifted_segment_as)

set_option maxHeartbeats 850000
set_option maxRecDepth 16000

private def u0 : Nat := 18763027314809381131708085706
private def u1 : Nat := 18763102872673107046031504842
private def n0 : Nat := 66454418481467595430734585502423984313908698653511
private def n1 : Nat := 66454686090409977798212283931043256094246770418503
private def r0 : Nat := 1231610859374120563570564632220009232526062474897761
private def r1 : Nat := 1231615819015436146840673018948592444320387763415393
private def y0 : Nat := 739800919954248506248761708251539359247146230878073
private def y1 : Nat := 739803899099146413521269745848545687303411631692665
private def z0 : Nat := 98751502193599944040896109371711216960053027766745
private def z1 : Nat := 1580030397783040240596696224776142009895079334484241
private def q1 : Nat := 166643831016180025375432804956858727606121648558885

def parameterCommon (t : Nat) : Nat := offset u0 67 0 t
def seedCommon (t : Nat) : Nat := offset n0 137 1 t
def startCommon (t : Nat) : Nat := offset r0 16 80 t
def landingCommon (t : Nat) : Nat := offset y0 1 89 t

def parameterSix (t : Nat) : Nat := offset u0 81 0 t
def seedSix (t : Nat) : Nat := offset n0 151 1 t
def startSix (t : Nat) : Nat := offset r0 30 80 t
def landingSix (t : Nat) : Nat := offset y0 15 89 t
def terminalSix (t : Nat) : Nat := offset z0 1 96 t

def parameterLow (t : Nat) : Nat := offset u1 85 0 t
def seedLow (t : Nat) : Nat := offset n1 155 1 t
def startLow (t : Nat) : Nat := offset r1 34 80 t
def landingLow (t : Nat) : Nat := offset y1 19 89 t
def highCutLow (t : Nat) : Nat := offset z1 9 96 t
def terminalLow (t : Nat) : Nat := offset q1 1 99 t

private theorem baseHistory : Segment n0 r0 79 121
    252287952890735798061324248037336279635 := by
  have a : Segment (Front4bRuptureThree.cut u0)
      168564364247701297220293747144744717486046753499815 9 20 615905 :=
    compile_word [6,1,1,1,2,1,2,3,3] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have b : Segment 168564364247701297220293747144744717486046753499815
      405011277037048905418340066534425082309308868302843 9 13 31211 :=
    compile_word [1,1,2,1,2,1,2,1,2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have c : Segment 405011277037048905418340066534425082309308868302843
      973124629628934766277976993359019640514419733252551 9 13 39023 :=
    compile_word [1,2,1,2,1,2,1,1,2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have d : Segment 973124629628934766277976993359019640514419733252551 r0 4 6 73 :=
    compile_word [1,1,2,2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  exact compose (Front4bRuptureThree.cutHistory u0) (compose (compose (compose a b) c) d)

private theorem baseLanding : Segment r0 y0 9 15 66301 :=
  compile_word [2,2,1,1,2,2,1,1,3] (by decide) (by decide) (by decide) (by decide)
    (by simp [ValWord]) (by decide)

private theorem baseSix : Segment y0 z0 7 14 4429 :=
  compile_word [2,1,2,1,1,1,6] (by decide) (by decide) (by decide) (by decide)
    (by simp [ValWord]) (by decide)

private theorem baseLow : Segment y1 z1 7 10 4429 :=
  compile_word [2,1,2,1,1,1,2] (by decide) (by decide) (by decide) (by decide)
    (by simp [ValWord]) (by decide)

private theorem baseAfterLow : Segment z1 q1 3 8 53 :=
  compile_word [2,3,3] (by decide) (by decide) (by decide) (by decide)
    (by simp [ValWord]) (by decide)

private theorem liftHistory {N R Y : Nat}
    (head : Segment N R 79 121 252287952890735798061324248037336279635)
    (exit : Segment R Y 9 15 66301) (t p : Nat) :
    Segment (offset N (137+p) 1 t) (offset R (16+p) 80 t)
      79 121 252287952890735798061324248037336279635 ∧
    Segment (offset R (16+p) 80 t) (offset Y (1+p) 89 t) 9 15 66301 := by
  exact ⟨shifted_segment_as head (15+p) 1 t (137+p) 1 (16+p) 80
      (by omega) rfl (by omega) (by decide),
    shifted_segment_as exit p 80 t (16+p) 80 (1+p) 89
      rfl rfl (by omega) (by decide)⟩

private theorem liftSeed {u N : Nat} (base : N=Front4bRuptureThree.seed u) (k t : Nat) :
    offset N (70+k) 1 t=Front4bRuptureThree.seed (offset u k 0 t) := by
  rw [base]
  simp only [offset, Front4bRuptureThree.seed, Nat.pow_add, Nat.pow_one, Nat.pow_zero,
    Nat.mul_one, Nat.mul_add, Nat.add_assoc]
  ac_rfl

/-- Common historical prefix through the first physical valuation-three exit. -/
theorem commonHistory (t : Nat) :
    seedCommon t=Front4bRuptureThree.seed (parameterCommon t) ∧
    Segment (seedCommon t) (startCommon t) 79 121 252287952890735798061324248037336279635 ∧
    Segment (startCommon t) (landingCommon t) 9 15 66301 ∧
    Segment (seedCommon t) (landingCommon t) 88 136 5142042067445424127819835797926184243522457 := by
  have parts : Segment (seedCommon t) (startCommon t) 79 121 252287952890735798061324248037336279635 ∧
      Segment (startCommon t) (landingCommon t) 9 15 66301 := liftHistory baseHistory baseLanding t 0
  exact ⟨liftSeed (u := u0) (N := n0) (by decide) 67 t, parts.1, parts.2, compose parts.1 parts.2⟩

/-- Physical continuation with a valuation-six return into the half-window,
with the original seed and the absolute books. -/
theorem sixHistory (t : Nat) :
    seedSix t=Front4bRuptureThree.seed (parameterSix t) ∧
    terminalSix t<2*seedSix t+1 ∧
    Segment (seedSix t) (startSix t) 79 121 252287952890735798061324248037336279635 ∧
    Segment (startSix t) (landingSix t) 9 15 66301 ∧
    Segment (seedSix t) (landingSix t) 88 136 5142042067445424127819835797926184243522457 ∧
    Segment (landingSix t) (terminalSix t) 7 14 4429 ∧
    Segment (seedSix t) (terminalSix t) 95 150 11631466315894908699939878140961282101169501203 := by
  have height : terminalSix t<2*seedSix t+1 := by
    simp only [terminalSix, seedSix, z0, n0, offset, Nat.reducePow, Nat.reduceMul]
    omega
  have parts : Segment (seedSix t) (startSix t) 79 121 252287952890735798061324248037336279635 ∧
      Segment (startSix t) (landingSix t) 9 15 66301 := liftHistory baseHistory baseLanding t 14
  have history : Segment (seedSix t) (landingSix t) 88 136 5142042067445424127819835797926184243522457 :=
    compose parts.1 parts.2
  have localPath : Segment (landingSix t) (terminalSix t) 7 14 4429 :=
    shifted_segment_as baseSix 0 89 t 15 89 1 96 (by decide) rfl rfl (by decide)
  exact ⟨liftSeed (u := u0) (N := n0) (by decide) 81 t, height, parts.1, parts.2,
    history, localPath, compose history localPath⟩

/-- Physical low continuation through a cut above eight times the original
seed, followed by entry into the B8 debt domain. -/
theorem lowHistory (t : Nat) :
    seedLow t=Front4bRuptureThree.seed (parameterLow t) ∧
    8*seedLow t<highCutLow t ∧ Front4bB8Debt.Admitted (seedLow t) (terminalLow t) ∧
    Segment (seedLow t) (startLow t) 79 121 252287952890735798061324248037336279635 ∧
    Segment (startLow t) (landingLow t) 9 15 66301 ∧
    Segment (seedLow t) (landingLow t) 88 136 5142042067445424127819835797926184243522457 ∧
    Segment (landingLow t) (highCutLow t) 7 10 4429 ∧
    Segment (seedLow t) (highCutLow t) 95 146 11631466315894908699939878140961282101169501203 ∧
    Segment (highCutLow t) (terminalLow t) 3 8 53 ∧
    Segment (seedLow t) (terminalLow t) 98 154 318777348511251027004382282079756069370844380673 := by
  have height : 8*seedLow t<highCutLow t := by
    simp only [seedLow, highCutLow, n1, z1, offset, Nat.reducePow, Nat.reduceMul]
    omega
  have admitted : Front4bB8Debt.Admitted (seedLow t) (terminalLow t) := by
    unfold Front4bB8Debt.Admitted
    simp only [seedLow, terminalLow, n1, q1, offset, Nat.reducePow, Nat.reduceMul]
    omega
  have base : Segment n1 r1 79 121 252287952890735798061324248037336279635 ∧
      Segment r1 y1 9 15 66301 := liftHistory baseHistory baseLanding 1 9
  have parts : Segment (seedLow t) (startLow t) 79 121 252287952890735798061324248037336279635 ∧
      Segment (startLow t) (landingLow t) 9 15 66301 := liftHistory base.1 base.2 t 18
  have history : Segment (seedLow t) (landingLow t) 88 136 5142042067445424127819835797926184243522457 :=
    compose parts.1 parts.2
  have localPath : Segment (landingLow t) (highCutLow t) 7 10 4429 :=
    shifted_segment_as baseLow 8 89 t 19 89 9 96 (by decide) rfl rfl (by decide)
  have toHigh : Segment (seedLow t) (highCutLow t) 95 146 11631466315894908699939878140961282101169501203 :=
    compose history localPath
  have last : Segment (highCutLow t) (terminalLow t) 3 8 53 :=
    shifted_segment_as baseAfterLow 0 96 t 9 96 1 99 (by decide) rfl rfl (by decide)
  exact ⟨liftSeed (u := u1) (N := n1) (by decide) 85 t, height, admitted, parts.1, parts.2,
    history, localPath, toHigh, last, compose toHigh last⟩

end CollatzCharacterBridge.Front4bAfterExpansiveThree
