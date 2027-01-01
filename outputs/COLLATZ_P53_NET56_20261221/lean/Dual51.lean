import Stress51R15Total
import Stress51EightCuts
import Stress51Canonical

namespace Dual51
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live NewDown weights522)
open R107Adaptive (Added135)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

/-- All recursive requests remain outside the entire phase being removed. -/
def Leaf (i j : Nat) : Prop :=
  Live j ∧ ¬Added135 j ∧ j%2048≠51 ∧ NewDown i j

def IH (i : Nat) : Prop := ∀ j, Leaf i j → Transfer j

theorem pathConv {x y k o b : Nat} {s : String} (p : Path x k y o b s) :
    Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

/-- The factorisation is over the actual positive input and terminates by halving. -/
theorem factor (k : Nat) (hk : 0<k) :
    ∃ e u : Nat, 0<u ∧ u%2=1 ∧ k=2^e*u := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k%2=1
    · exact ⟨0,k,hk,h,by simp⟩
    · obtain ⟨e,u,hu,ho,he⟩ := ih (k/2) (by omega) (by omega)
      refine ⟨e+1,u,hu,ho,?_⟩
      rw [Nat.pow_succ, show 2^e*2*u=2*(2^e*u) by ac_rfl]
      omega

/-- A pair of forward implications suffices at every possible valuation of K.
    The two inputs of the callbacks may have unrelated physical prefixes. -/
theorem dual {K : Nat} (hp : 0 < K)
    (left : Converges (24*K-1)) (right : Converges (9*K-1)) :
    Converges (8*K-1) := by
  obtain ⟨e,u,hu,ho,hk⟩ := factor K hp
  have odd : (3^(e+2)*u)%2=1 := by
    have H (r : Nat) : (3^r : Nat)%2=1 := by
      induction r with
      | zero => decide
      | succ r ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    rw [Nat.mul_mod, H, ho]
  have hs : 8*K = 2^(e+3)*u := by
    rw [hk,Nat.pow_add,show (2:Nat)^3=8 by decide]; ac_rfl
  by_cases hn : (3^(e+2)*u)%4=3
  · have hh : 9*K=2^e*(9*u) := by rw [hk]; ac_rfl
    apply (converges_shift _ (e+3+2)).mp
    rw [hs, Nexo51R15Total.dualMeet e u hu hn, ← hh]
    exact (converges_shift _ (e+2)).mpr right
  · have hm : (3^(e+3)*u)%4=3 := by
      have hh : 3^(e+3)*u=3*(3^(e+2)*u) := by
        rw [show e+3=e+2+1 by omega,Nat.pow_succ]; ac_rfl
      rw [hh]; omega
    apply (converges_shift _ (e+3+2)).mp
    rw [hs, Nexo51R15Adaptive.pairMeet (e+3) u hu hm, ← hs,
      show 3*(8*K-1)+2=24*K-1 by omega]
    exact (converges_shift _ (e+3+2)).mpr left

theorem addedPhase {i : Nat} (h : Added135 i) : i%2048=1137 := by
  obtain ⟨t,rfl⟩ := h
  unfold R107Adaptive.index61
  omega

/-- The prior eight cuts are used as one block. Their complement suffices
    because an additional route never requests an index in phase 51. -/
def Rest (extra : Nat → Prop) : Prop :=
  ∀ i, Live i → ¬Added135 i → ¬Nexo51EightCuts.Covered i → ¬extra i → Transfer i

theorem oldPhase {i : Nat} (h : Nexo51EightCuts.Covered i) : i%2048 = 51 := by
  have hm := Nexo51EightCuts.coveredResidues h
  omega

theorem combine (extra : Nat → Prop)
    (phase : ∀ i, extra i → i%2048=51)
    (pay : ∀ i, extra i → IH i → Transfer i) :
    CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ Rest extra := by
  constructor
  · exact fun h i hi hn _ _ => h i hi hn
  · intro h
    apply Nexo51EightCuts.residual_iff.mpr
    intro i hi hn hs h19 h27 hnew
    by_cases he : extra i
    · apply pay i he
      rintro j ⟨hl,ha,hout,_⟩
      exact h j hl ha (fun h' => hout (oldPhase h')) (fun h' => hout (phase j h'))
    · exact h i hi hn (by
        rintro (h₁ | h₂ | h₃ | h₄)
        · exact hs h₁
        · exact h19 h₂
        · exact h27 h₃
        · exact hnew h₄) he

end Dual51
