import Front4bRuptureThree

namespace CollatzCharacterBridge.Front4bExpansiveExitSeven

open A2CertifiedLanding (PaidMeeting)
open A2Header (physical_endpoint)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open StagedCylinder (Segment compose offset shifted_segment_as)

set_option maxHeartbeats 850000
set_option maxRecDepth 16000

private def parameterBase : Nat := 180583857884412709221783909834
private def seedBase : Nat := 639587368365484421972777118772004634793887103296327
private def startBase : Nat := 11853579737773520911886179365662038894121883844636297
private def preExitBase : Nat := 56961428217430715846839762806231912000244394461419989
private def terminalBase : Nat := 1335033473846032402660306940771060437505727995189531
private def sourceBase : Nat := 593348210598236623404580862564915750002545775639791

def parameter (t : Nat) : Nat := offset parameterBase 71 17 t
def seed (t : Nat) : Nat := offset seedBase 141 18 t
def start (t : Nat) : Nat := offset startBase 20 97 t
def preExit (t : Nat) : Nat := offset preExitBase 8 106 t
def terminal (t : Nat) : Nat := offset terminalBase 1 107 t
def source (t : Nat) : Nat := offset sourceBase 3 105 t

private theorem baseHistory : Segment seedBase startBase 79 121
    252287952890735798061324248037336279635 := by
  have a : Segment (Front4bRuptureThree.cut parameterBase)
      1622339651643390375082577666503182175544029691423399 9 20 615905 :=
    compile_word [6,1,1,1,2,1,2,3,3] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have b : Segment 1622339651643390375082577666503182175544029691423399
      3898011641027447845794723658420670747220841847691259 9 13 31211 :=
    compile_word [1,1,2,1,2,1,2,1,2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have c : Segment 3898011641027447845794723658420670747220841847691259
      9365791397746979485934759004967536903997537852552135 9 13 39023 :=
    compile_word [1,2,1,2,1,2,1,1,2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have d : Segment 9365791397746979485934759004967536903997537852552135
      startBase 4 6 73 :=
    compile_word [1,1,2,2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  exact compose (Front4bRuptureThree.cutHistory parameterBase)
    (compose (compose (compose a b) c) d)

private theorem baseBlocks : Segment startBase preExitBase 9 12 41093 :=
  compile_word [2,1,1,2,1,1,2,1,1] (by decide) (by decide) (by decide) (by decide)
    (by simp [ValWord]) (by decide)

private theorem baseExit : Segment preExitBase terminalBase 1 7 1 :=
  compile_word [7] (by decide) (by decide) (by decide) (by decide)
    (by simp [ValWord]) (by decide)

private theorem baseSource : Segment sourceBase terminalBase 2 2 5 :=
  compile_word [1,1] (by decide) (by decide) (by decide) (by decide)
    (by simp [ValWord]) (by decide)

/-- Three expanding blocks followed by the physical valuation seven give a
paid meeting above the half-window on a common affine progression. -/
theorem capture (t : Nat) :
    seed t = Front4bRuptureThree.seed (parameter t) ∧
      0 < source t ∧ source t % 2 = 1 ∧ source t < seed t ∧
      2 * seed t + 1 < terminal t ∧ 4 * terminal t = 9 * source t + 5 ∧
      Segment (seed t) (start t) 79 121 252287952890735798061324248037336279635 ∧
      Segment (start t) (preExit t) 9 12 41093 ∧
      Segment (preExit t) (terminal t) 1 7 1 ∧
      Segment (start t) (terminal t) 10 19 127375 ∧
      Segment (seed t) (terminal t) 89 140 15235972162171265458345380370963087756903115 ∧
      Segment (source t) (terminal t) 2 2 5 ∧
      orbit (seed t) 89 = orbit (source t) 2 ∧ PaidMeeting (seed t) := by
  have historical : seed t = Front4bRuptureThree.seed (parameter t) := by
    simp only [seed, parameter, seedBase, parameterBase, offset, Front4bRuptureThree.seed,
      Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
  have sourceData : 0 < source t ∧ source t % 2 = 1 ∧ source t < seed t := by
    simp only [source, seed, sourceBase, seedBase, offset, Nat.reducePow, Nat.reduceMul]
    omega
  have terminalData : 0 < terminal t ∧ terminal t % 2 = 1 := by
    simp only [terminal, terminalBase, offset, Nat.reducePow, Nat.reduceMul]
    omega
  have high : 2 * seed t + 1 < terminal t := by
    simp only [seed, terminal, seedBase, terminalBase, offset, Nat.reducePow, Nat.reduceMul]
    omega
  have history : Segment (seed t) (start t) 79 121 252287952890735798061324248037336279635 :=
    shifted_segment_as baseHistory 19 18 t 141 18 20 97 (by decide) rfl rfl (by decide)
  have blocks : Segment (start t) (preExit t) 9 12 41093 :=
    shifted_segment_as baseBlocks 7 97 t 20 97 8 106 (by decide) rfl rfl (by decide)
  have exit : Segment (preExit t) (terminal t) 1 7 1 :=
    shifted_segment_as baseExit 0 106 t 8 106 1 107 (by decide) rfl rfl (by decide)
  have suffix : Segment (start t) (terminal t) 10 19 127375 := compose blocks exit
  have original : Segment (seed t) (terminal t) 89 140 15235972162171265458345380370963087756903115 :=
    compose history suffix
  have auxiliary : Segment (source t) (terminal t) 2 2 5 :=
    shifted_segment_as baseSource 0 105 t 3 105 1 107 (by decide) rfl rfl (by decide)
  obtain ⟨wp, wo, wl⟩ := sourceData
  obtain ⟨yp, yo⟩ := terminalData
  have meeting := (physical_endpoint original.physical).trans (physical_endpoint auxiliary.physical).symm
  exact ⟨historical, wp, wo, wl, high, auxiliary.book, history, blocks, exit, suffix, original,
    auxiliary, meeting, ⟨source t, terminal t, _, _, _, _, _, _, wp, wo, wl, yp, yo, original, auxiliary⟩⟩

end CollatzCharacterBridge.Front4bExpansiveExitSeven
