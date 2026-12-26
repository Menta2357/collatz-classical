import TailCut34High341Simple
import TailCut34High341Middle
import TailCut34High341Row10
import TailCut34High341Row4
namespace TailCut34High341All
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
open Rest28Triple (Get)
open TailBudget (Slack)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

theorem branch (s outer : Nat)
    (slack : Slack 4194304 outer (A1563Cut34.a (65+256*s))) (get : Get outer)
    (ih : ∀ j, newRank j<newRank (A1563Cut34.a (65+256*s)) → Transfer j) : Transfer (A1563Cut34.a (65+256*s)) := by
  by_cases a : s%4=0
  · have eq : 65+256*s=65+1024*(s/4) := by omega
    rw [eq] at slack ih ⊢
    exact TailCut34High341Row10.branch _ outer (by unfold Slack at *; omega) get ih
  by_cases a : s%4=2
  · have eq : 65+256*s=577+1024*(s/4) := by omega
    rw [eq] at slack ⊢
    exact TailCut34High341Row4.branch _ outer slack get
  by_cases a : s%4=3
  · have eq : 65+256*s=833+1024*(s/4) := by omega
    rw [eq] at slack ih ⊢
    exact TailCut34High341Middle.row3mod4 _ outer (by unfold Slack at *; omega) get ih
  by_cases a : s%8=1
  · have eq : 65+256*s=321+2048*(s/8) := by omega
    rw [eq] at slack ⊢
    exact TailCut34High341Simple.row5mod8 _ outer (by unfold Slack at *; omega) get
  by_cases a : s%16=5
  · have eq : 65+256*s=1345+4096*(s/16) := by omega
    rw [eq] at slack ⊢
    exact TailCut34High341Simple.row1mod16 _ outer (by unfold Slack at *; omega) get
  by_cases a : s%32=13
  · have eq : 65+256*s=3393+8192*(s/32) := by omega
    rw [eq] at slack ⊢
    exact TailCut34High341Simple.row73mod96 _ outer (by unfold Slack at *; omega) get
  · have a : s%32=29 := by omega
    have eq : 65+256*s=7489+8192*(s/32) := by omega
    rw [eq] at slack ⊢
    exact TailCut34High341Middle.row25mod96 _ outer slack get
#print axioms branch
end TailCut34High341All
