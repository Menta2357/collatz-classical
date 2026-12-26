import TailEvenCleanRecurrence
import TailEvenClean36Uniform
import TailCleanLast54
namespace ShadowHistoricalEvenAtlas
open CollatzCharacterBridge.CoberturaInverted
open TailEvenCleanDirect (Clean BoundedClean)
open P53Balance (newRank)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def Covered (a : Nat) : Prop :=
  a%96=0 ∨ a%128=0 ∨ a%864=36 ∨
  a%96=12 ∨ a%96=24 ∨ a%96=40 ∨ a%96=52 ∨ a%96=76 ∨ a%96=84 ∨ a%96=88 ∨ a%96=72 ∨ a%288=112 ∨ a%288=208 ∨ a%288=28 ∨ a%288=220 ∨ a%288=48 ∨ a%288=240 ∨ a%288=60 ∨ a%288=156 ∨ a%864=432 ∨ a%96=28 ∨ a%96=48 ∨ a%1728=132 ∨ a%1728=708
theorem even (a : Nat) (h : Covered a) : a%2=0 := by
  unfold Covered at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
theorem bounded (a : Nat) (h : Covered a) : BoundedClean (2^86) a := by
  unfold Covered at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have H := TailEvenCleanRecurrence.transferDiv96 a (Nat.dvd_of_mod_eq_zero h)
    intro pay
    apply H
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide : TailEvenCleanRecurrence.cap≤2^86)))
  · rw [show a=128*(a/128) by omega]
    intro pay
    apply TailEvenCleanRecurrence.transfer128
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide : TailEvenCleanRecurrence.cap≤2^86)))
  · rw [show a=36+864*(a/864) by omega]
    exact TailEvenClean36Uniform.bounded _
  · rw [show a=12+96*(a/96) by omega]
    intro pay
    apply TailEvenCleanDirect.transfer12_96
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=24+96*(a/96) by omega]
    intro pay
    apply TailEvenCleanDirect.transfer24_96
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=40+96*(a/96) by omega]
    intro pay
    apply TailEvenCleanDirect.transfer40_96
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=52+96*(a/96) by omega]
    intro pay
    apply TailEvenCleanDirect.transfer52_96
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=76+96*(a/96) by omega]
    intro pay
    apply TailEvenCleanDirect.transfer76_96
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=84+96*(a/96) by omega]
    intro pay
    apply TailEvenCleanDirect.transfer84_96
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=88+96*(a/96) by omega]
    intro pay
    apply TailEvenCleanDirect.transfer88_96
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=72+96*(a/96) by omega]
    intro pay
    apply TailEvenCleanDirect.transfer72_96
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=112+288*(a/288) by omega]
    intro pay
    apply TailEvenCleanMore.transfer112_288
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=208+288*(a/288) by omega]
    intro pay
    apply TailEvenCleanMore.transfer208_288
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=28+288*(a/288) by omega]
    intro pay
    apply TailEvenCleanMore.transfer28_288
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=220+288*(a/288) by omega]
    intro pay
    apply TailEvenCleanMore.transfer220_288
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=48+288*(a/288) by omega]
    intro pay
    apply TailEvenCleanMore.transfer48_288
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=240+288*(a/288) by omega]
    intro pay
    apply TailEvenCleanMore.transfer240_288
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=60+288*(a/288) by omega]
    intro pay
    apply TailEvenCleanMore.transfer60_288
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=156+288*(a/288) by omega]
    intro pay
    apply TailEvenCleanMore.transfer156_288
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=432+864*(a/864) by omega]
    intro pay
    apply TailEvenCleanMore.transfer432_864
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=28+96*(a/96) by omega]
    intro pay
    apply TailEvenCleanMore.transfer28_96
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=48+96*(a/96) by omega]
    intro pay
    apply TailEvenCleanMore.transfer48_96
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=132+1728*(a/1728) by omega]
    intro pay
    apply TailEvenCleanMore.transfer132_1728
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
  · rw [show a=708+1728*(a/1728) by omega]
    intro pay
    apply TailEvenCleanMore.transfer708_1728
    intro i cl size
    exact pay i cl (Nat.le_trans size (Nat.mul_le_mul_right _ (by decide)))
end ShadowHistoricalEvenAtlas
