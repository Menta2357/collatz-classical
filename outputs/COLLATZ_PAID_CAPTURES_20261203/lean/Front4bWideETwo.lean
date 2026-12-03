import Front4bAfterExpansiveThree

namespace CollatzCharacterBridge.Front4bWideETwo

open Front4bAfterExpansiveThree (commonHistory landingCommon parameterCommon seedCommon)
open StagedCylinder (Segment compose offset shifted_segment_as)

set_option maxHeartbeats 850000
set_option maxRecDepth 16000

private def parameterBase : Nat := 18763102872673107046031504842
private def seedBase : Nat := 66454686090409977798212283931043256094246770418503
private def landingBase : Nat := 739803899099146413521269745848545687303411631692665
private def terminalBase : Nat := 1580030397783040240596696224776142009895079334484241

def parameter (t : Nat) : Nat := offset parameterBase 77 0 t
def seed (t : Nat) : Nat := offset seedBase 147 1 t
def landing (t : Nat) : Nat := offset landingBase 11 89 t
def terminal (t : Nat) : Nat := offset terminalBase 1 96 t

private theorem shiftIndex (x b c t : Nat) :
    offset (offset x b c 512) (b+10) c t = offset x b c (512+1024*t) := by
  simp only [offset, Nat.pow_add, Nat.mul_add, Nat.add_assoc]
  change x + (2^b * 3^c * 512 + 2^b * 1024 * 3^c * t) =
    x + (2^b * 3^c * 512 + 2^b * 3^c * (1024*t))
  ac_rfl

private theorem baseSuffix : Segment landingBase terminalBase 7 10 4429 := by
  obtain ⟨_,_,_,_,_,_,localPath,_,_,_⟩ := Front4bAfterExpansiveThree.lowHistory 0
  exact localPath

/-- The physical return with valuation two across the full wider cylinder. -/
theorem history (t : Nat) :
    seed t=Front4bRuptureThree.seed (parameter t) ∧
      terminal t=1580030397783040240596696224776142009895079334484241+2*3^96*t ∧
      23*seed t<terminal t ∧ terminal t<24*seed t ∧ terminal t%9=4 ∧
      Segment (seed t) (landing t) 88 136 5142042067445424127819835797926184243522457 ∧
      Segment (landing t) (terminal t) 7 10 4429 ∧
      Segment (seed t) (terminal t) 95 146 11631466315894908699939878140961282101169501203 := by
  have parameterId : parameter t=parameterCommon (512+1024*t) :=
    shiftIndex 18763027314809381131708085706 67 0 t
  have seedId : seed t=seedCommon (512+1024*t) :=
    shiftIndex 66454418481467595430734585502423984313908698653511 137 1 t
  have landingId : landing t=landingCommon (512+1024*t) :=
    shiftIndex 739800919954248506248761708251539359247146230878073 1 89 t
  have bounds : 23*seed t<terminal t ∧ terminal t<24*seed t ∧ terminal t%9=4 := by
    simp only [seed, terminal, seedBase, terminalBase, offset, Nat.reducePow, Nat.reduceMul]
    omega
  obtain ⟨seedEq,_,_,initial⟩ := commonHistory (512+1024*t)
  have origin : seed t=Front4bRuptureThree.seed (parameter t) := by
    rw [seedId, parameterId, seedEq]
  have head : Segment (seed t) (landing t) 88 136 5142042067445424127819835797926184243522457 := by
    rw [seedId, landingId]
    exact initial
  have tail : Segment (landing t) (terminal t) 7 10 4429 :=
    shifted_segment_as baseSuffix 0 89 t 11 89 1 96 rfl rfl rfl (by decide)
  exact ⟨origin,rfl,bounds.1,bounds.2.1,bounds.2.2,head,tail,compose head tail⟩

/-- Exact parameter class for residue 273 at the terminal cut. -/
theorem residue512 (t : Nat) : terminal t%512=273 ↔ t%256=0 := by
  have expand : terminal t = (273+258*t)+512*(terminalBase/512+(2*3^96/512)*t) := by
    simp only [terminal, terminalBase, offset, Nat.reducePow, Nat.reduceDiv, Nat.reduceMul]
    omega
  have reduced : terminal t%512=(273+258*t)%512 := by
    rw [expand, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  rw [reduced]
  constructor
  · intro h
    have divEq := Nat.mod_add_div (273+258*t) 512
    rw [h] at divEq
    have eq : 129*t=256*((273+258*t)/512) := by omega
    have scale := congrArg (129*·) eq
    have restore : t+256*(65*t)=256*(129*((273+258*t)/512)) := by omega
    have mods := congrArg (·%256) restore
    change (t+256*(65*t))%256=(256*(129*((273+258*t)/512)))%256 at mods
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.mul_mod_right] at mods
    exact mods
  · intro h
    have divEq := Nat.mod_add_div t 256
    rw [h, Nat.zero_add] at divEq
    have rewriteEq : 273+258*t=273+512*(129*(t/256)) := by omega
    rw [rewriteEq, Nat.add_mod, Nat.mul_mod_right]

end CollatzCharacterBridge.Front4bWideETwo
