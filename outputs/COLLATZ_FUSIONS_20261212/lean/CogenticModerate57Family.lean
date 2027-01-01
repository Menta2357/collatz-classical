import A2CertifiedLanding
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.CogenticModerate57Family

open A2Header (physical_endpoint)
open A2CertifiedLanding (PaidMeeting)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open StagedCylinder (Segment compose offset shifted_segment_as)

set_option maxHeartbeats 850000
set_option maxRecDepth 12000

private def seedBase : Nat := 400700333883387
private def bankBase : Nat := 812334389264383
private def ruptureBase : Nat := 533574399007710773
private def terminalBase : Nat := 1172404685319677
private def sourceBase : Nat := 308781480907239
private def primaryBase : Nat := 521068749030967

def seed (t : Nat) : Nat := offset seedBase 47 0 t
def bank (t : Nat) : Nat := offset bankBase 29 12 t
def rupture (t : Nat) : Nat := offset ruptureBase 13 28 t
def terminal (t : Nat) : Nat := offset terminalBase 1 30 t
def source (t : Nat) : Nat := offset sourceBase 7 25 t
def primary (t : Nat) : Nat := offset primaryBase 3 28 t

private theorem baseBank : Segment seedBase bankBase 12 18 1346485 := by
  have left : Segment seedBase 570528405080059 6 9 1085 :=
    compile_word [1,2,1,2,1,2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have right : Segment 570528405080059 bankBase 6 9 1085 :=
    compile_word [1,2,1,2,1,2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  exact compose left right

private theorem baseOnes : Segment bankBase ruptureBase 16 16 42981185 := by
  have left : Segment bankBase 20819241906107903 8 8 6305 :=
    compile_word [1,1,1,1,1,1,1,1] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have right : Segment 20819241906107903 ruptureBase 8 8 6305 :=
    compile_word [1,1,1,1,1,1,1,1] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  exact compose left right

private theorem baseExit : Segment ruptureBase terminalBase 2 12 35 :=
  compile_word [5,7] (by decide) (by decide) (by decide) (by decide)
    (by simp [ValWord]) (by decide)

private theorem baseSource : Segment sourceBase terminalBase 5 6 251 :=
  compile_word [1,1,2,1,1] (by decide) (by decide) (by decide) (by decide)
    (by simp [ValWord]) (by decide)

private theorem basePrimary : Segment primaryBase terminalBase 2 2 5 :=
  compile_word [1,1] (by decide) (by decide) (by decide) (by decide)
    (by simp [ValWord]) (by decide)

private theorem sourceData (t : Nat) :
    0<source t ∧ source t%2=1 ∧ source t<seed t := by
  simp only [source, seed, sourceBase, seedBase, offset, Nat.reducePow, Nat.reduceMul]
  omega

private theorem terminalData (t : Nat) : 0<terminal t ∧ terminal t%2=1 :=
  by simp only [terminal, terminalBase, offset, Nat.reducePow, Nat.reduceMul]; omega

/-- The original, primary and paid physical words retain their separate
books throughout the common dyadic lift. -/
theorem capture (t : Nat) :
    0<source t ∧ source t%2=1 ∧ source t<seed t ∧ seed t<primary t ∧
      2*seed t<terminal t ∧
      Segment (seed t) (bank t) 12 18 1346485 ∧
      Segment (bank t) (rupture t) 16 16 42981185 ∧
      Segment (rupture t) (terminal t) 2 12 35 ∧
      Segment (seed t) (terminal t) 30 46 623662510398365 ∧
      Segment (source t) (terminal t) 5 6 251 ∧
      Segment (primary t) (terminal t) 2 2 5 ∧
      orbit (seed t) 30=orbit (source t) 5 ∧ PaidMeeting (seed t) := by
  obtain ⟨wp,wo,wl⟩ := sourceData t
  obtain ⟨yp,yo⟩ := terminalData t
  have highPrimary : seed t<primary t := by
    simp only [seed, primary, seedBase, primaryBase, offset, Nat.reducePow, Nat.reduceMul]
    omega
  have highTerminal : 2*seed t<terminal t := by
    simp only [seed, terminal, seedBase, terminalBase, offset, Nat.reducePow, Nat.reduceMul]
    omega
  have head : Segment (seed t) (bank t) 12 18 1346485 :=
    shifted_segment_as baseBank 28 0 t 47 0 29 12 (by decide) rfl rfl (by decide)
  have ones : Segment (bank t) (rupture t) 16 16 42981185 :=
    shifted_segment_as baseOnes 12 12 t 29 12 13 28 (by decide) rfl rfl (by decide)
  have exit : Segment (rupture t) (terminal t) 2 12 35 :=
    shifted_segment_as baseExit 0 28 t 13 28 1 30 (by decide) rfl rfl (by decide)
  have original : Segment (seed t) (terminal t) 30 46 623662510398365 :=
    compose (compose head ones) exit
  have auxiliary : Segment (source t) (terminal t) 5 6 251 :=
    shifted_segment_as baseSource 0 25 t 7 25 1 30 (by decide) rfl rfl (by decide)
  have primaryPath : Segment (primary t) (terminal t) 2 2 5 :=
    shifted_segment_as basePrimary 0 28 t 3 28 1 30 (by decide) rfl rfl (by decide)
  have meeting := (physical_endpoint original.physical).trans
    (physical_endpoint auxiliary.physical).symm
  exact ⟨wp,wo,wl,highPrimary,highTerminal,head,ones,exit,original,auxiliary,primaryPath,meeting,
    ⟨source t,terminal t,_,_,_,_,_,_,wp,wo,wl,yp,yo,original,auxiliary⟩⟩

end CollatzCharacterBridge.CogenticModerate57Family
