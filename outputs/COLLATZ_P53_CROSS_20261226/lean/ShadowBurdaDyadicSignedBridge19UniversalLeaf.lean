import ShadowBurdaDyadicSignedBridge19AdaptiveChecks
namespace ShadowBurdaDyadicSignedBridge19UniversalLeaf
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 5000000
def leaf : Prog := ⟨19918748211,30958682112⟩
theorem ok : checkLeaf leaf ∧ separate leaf ∧ JointGate92V7Last22Guard.AvoidGate leaf.a leaf.d ∧ AutoRank.high weights522 leaf.a leaf.d=1 := by decide +kernel
theorem paid (a v : Nat) (B : 4096*(2*leaf.at v+1)<729*(2*a+1))
    (get : Rest28Triple.Get a) : Transfer (leaf.at v) := by
  have P := AutoRank.upper weights522 leaf.a leaf.d v
  rw [ok.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*leaf.at v+1) P
  have K : newRank (leaf.at v)≤2*leaf.at v+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*a+1)
    (AutoRank.baseBound (fun g => decide (a%g.m=g.r)) weights522)
  have H : 2*a+1≤newRank a := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  apply payExact ok.1 ok.2.1 (by unfold NewDown; omega) (by simp only [leaf,Prog.at]; omega) ok.2.2.1 get
  · rintro ⟨v',e,_⟩
    unfold Phase1107GuardedCandidate.a at e
    simp only [leaf,Prog.at] at e
    omega
  · rintro ⟨r,rm,v',e,_⟩
    have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
    have he : Phase1107AdaptiveNet.val r v'%49152=1107 := by
      unfold Phase1107AdaptiveNet.val
      rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
      simp
    rw [←e] at he
    simp only [leaf,Prog.at] at he
    omega
  · rintro ⟨v',_,_,e⟩
    unfold NineCRT.origin NineCRT.idx at e
    simp only [leaf,Prog.at] at e
    omega
end ShadowBurdaDyadicSignedBridge19UniversalLeaf
