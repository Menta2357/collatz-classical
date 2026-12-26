import TailCut34High13_677
import TailCut34High1557
import TailCut34High21
import TailCut34High29
import TailCut34High341All
import TailCut34High37
import TailCut34High69
import TailCut34High941
namespace TailCut34All
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def Cut (j : Nat) : Prop := ∃ t, j=A1563Cut34.a t

theorem branch (t outer : Nat)
    (slack : Slack 4194304 outer (A1563Cut34.a t)) (get : Get outer)
    (ih : ∀ j, newRank j<newRank (A1563Cut34.a t) → Transfer j) : Transfer (A1563Cut34.a t) := by
  by_cases h65 : t%256=65
  · have eq : t=65+256*(t/256) := by omega
    rw [eq] at slack ih ⊢
    exact TailCut34High341All.branch (t/256) outer slack get ih
  · by_cases h246 : t%256=246
    · have eq : t=246+256*(t/256) := by omega
      rw [eq] at slack ⊢
      exact TailCut34High13_677.r13 (t/256) outer (by unfold Slack at *; omega) get
    · by_cases h146 : t%256=146
      · have eq : t=146+256*(t/256) := by omega
        rw [eq] at slack ⊢
        exact TailCut34High941.branch (t/256) outer (by unfold Slack at *; omega) get
      · by_cases h73 : t%256=73
        · have eq : t=73+256*(t/256) := by omega
          rw [eq] at slack ih ⊢
          exact TailCut34High21.branch (t/256) outer (by unfold Slack at *; omega) get ih
        · by_cases h239 : t%256=239
          · have eq : t=239+256*(t/256) := by omega
            rw [eq] at slack ⊢
            exact TailCut34High37.branch (t/256) outer (by unfold Slack at *; omega) get
          · by_cases h223 : t%256=223
            · have eq : t=223+256*(t/256) := by omega
              rw [eq] at slack ⊢
              exact TailCut34High13_677.r677 (t/256) outer (by unfold Slack at *; omega) get
            · by_cases h156 : t%256=156
              · have eq : t=156+256*(t/256) := by omega
                rw [eq] at slack ⊢
                exact TailCut34High29.branch (t/256) outer (by unfold Slack at *; omega) get
              · by_cases h137 : t%256=137
                · have eq : t=137+256*(t/256) := by omega
                  rw [eq] at slack ih ⊢
                  exact TailCut34High1557.branch (t/256) outer (by unfold Slack at *; omega) get ih
                · by_cases h59 : t%256=59
                  · have eq : t=59+256*(t/256) := by omega
                    rw [eq] at slack ⊢
                    exact TailCut34High69.branch (t/256) outer (by unfold Slack at *; omega) get
                  · have no : ¬TailCut34LowRank.HighResidue t := by unfold TailCut34LowRank.HighResidue; omega
                    exact TailCut34LowRank.branch t outer (by unfold Slack at *; omega) get (TailCut34LowRank.lowOfOther t no) ih

#print axioms branch
end TailCut34All
