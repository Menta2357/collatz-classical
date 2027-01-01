import NexoAffine107
import K2Admit96
namespace NexoLower125
open K2Period NexoMatch42 CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank weights522)
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 8192
set_option maxRecDepth 65536
def w (z : Nat) := 2^64*z+14554241653716343095
def off (n : Nat) := (row n).1*14554241653716343095+(row n).2
def slope (n : Nat) := (row n).1*2^64
def ok (n : Nat) := decide (
  slope n%Q=0 ∧ 9*(2*off n+1)*2^36+7<2^5335*K2Period.r ∧
  9*(2*slope n)*2^36<2^5335*M ∧
  (K2Admit96.ok (off n%Q)=true ∨ off n%Q=364926674644119079803))
private theorem price (a b t i f g : Nat) (E : 9*i+7=2^5335*(f+g*t))
    (h : 9*(2*b+1)*2^36+7<2^5335*f) (l : 9*(2*a)*2^36<2^5335*g) :
    newRank (b+a*t)<newRank i := by
  have ub : newRank (b+a*t) ≤ 2^36*(2*(b+a*t)+1) := Nat.mul_le_mul_right _ (TailSlack512.weightBound _)
  have lb : 1*(2*i+1) ≤ newRank i := Nat.mul_le_mul_right _ (AutoRank.baseBound (fun g => decide (i%g.m=g.r)) weights522)
  have mul := Nat.mul_le_mul_right t l.le
  rw [Nat.mul_add,←Nat.mul_assoc (2^5335) g] at E
  rw [Nat.mul_right_comm _ (2^36) t,Nat.mul_assoc 9 (2*a) t,Nat.mul_assoc 2 a t] at mul
  omega
theorem pay (i t n : Nat) (E : 9*i+7=2^5335*(K2Period.r+M*t))
    (cone : NexoStrictCone.Cone newRank LiveNow K17FirstTwo.Candidate Transfer i)
    (h : ok n=true) : Transfer (label w n t) := by
  unfold NexoLower125.ok at h
  obtain ⟨step,base,sl,adm⟩ := of_decide_eq_true h
  have e : label w n t=off n+slope n*t := by unfold label w off slope;ring
  rw [e]
  have r : (off n+slope n*t)%Q=off n%Q := by
    rw [Nat.add_mod,Nat.mul_mod,step,Nat.zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
  have a : LiveNow (off n+slope n*t) ∧ ¬K17FirstTwo.Candidate (off n+slope n*t) := by
    rcases adm with v|v
    · exact K2Admit96.component _ v _ r
    · rw [v] at r
      have m : (off n+slope n*t)%65536=19323 := by
        rw [←Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ Q),r]
      refine ⟨K2Cone108.admission r (by decide +kernel) (by decide +kernel) (K2Cone10.nd719 _ m),K2Fine.fresh _ ?_⟩
      unfold K2Fine.Fine
      rw [r]
      decide +kernel
  exact cone _ a.1 a.2 (price _ _ _ _ K2Period.r M E base sl)
def rows : List Nat := [18, 38, 78, 93, 125, 126, 165, 181, 184, 189, 248, 251, 282, 292, 295, 313, 332, 335, 349, 357, 369, 380, 410, 440, 443, 459, 466, 471, 473, 481, 482, 510, 515, 521, 541, 591, 602, 603, 626, 627, 650, 662, 676, 715, 716, 719, 736, 756, 760, 769, 771, 772, 788, 799, 802, 809, 815, 817, 819, 820, 822, 823]
theorem valid : rows.all ok=true := by decide +kernel
end NexoLower125
