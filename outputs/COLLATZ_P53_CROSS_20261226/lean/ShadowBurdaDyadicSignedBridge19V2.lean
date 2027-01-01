import ShadowBurdaDyadicSignedPriceCutV3
namespace ShadowBurdaDyadicSignedBridge19V2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522 NewDown)
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck
set_option maxHeartbeats 5000000
def root : Prog := ⟨5124244844663149,864691128455135232⟩
def leaf : Prog := ⟨3611125873203,609359740010496⟩
def src : Prog := ⟨519835,524288⟩
def large : Prog := ⟨6561*519835+1640,6561*524288⟩
theorem paired (t : Nat) :
    Converges (src.at t) ↔ Converges (large.at t) := by
  have E := meet_sound src 19 large 19 (by decide +kernel) t
  have H := converges_shift (src.at t) 19
  rw [E] at H
  exact H.symm.trans (converges_shift (large.at t) 19)
#eval ShadowBurdaGenericCheck.liveCheck 563
#eval ShadowBurdaGenericCheck.check 563
#eval decide (ShadowBurdaRational13Historical1107.checkLeaf leaf)
#eval decide (ShadowBurdaRational13Historical1107.separate leaf)
#eval decide (JointGate92V7Last22Guard.AvoidGate leaf.a leaf.d)
#eval AutoRank.high weights522 leaf.a leaf.d
theorem price (w : Nat) : NewDown (root.at w) (leaf.at w) := by
  have S := AutoRank.upper weights522 leaf.a leaf.d w
  have H0 := Nat.mul_le_mul_right (2*root.at w+1)
    (AutoRank.baseBound (fun g => decide ((root.at w)%g.m=g.r)) weights522)
  have H : 2*root.at w+1≤newRank (root.at w) := by
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  have J : AutoRank.high weights522 leaf.a leaf.d=1 := by decide +kernel
  rw [J] at S
  have L := Nat.mul_le_mul_right (2*leaf.at w+1) S
  have K : newRank (leaf.at w)≤2*leaf.at w+1 := by
    simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  unfold NewDown
  simp only [root,leaf,Prog.at] at H K ⊢
  omega
theorem pay (w : Nat) (get : Rest28Triple.Get (root.at w)) : Transfer (root.at w) := by
  have P : Transfer (leaf.at w) := by
    apply ShadowBurdaRational13Historical1107.payExact (p:=leaf) (w:=w) (by decide +kernel) (by decide +kernel)
      (price w) (by simp only [leaf,Prog.at]; omega) (by decide +kernel) get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [leaf,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp ShadowBurdaRational13Historical1107.adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [leaf,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [leaf,Prog.at] at e
      omega
  have A := meet_sound (xp root) 58 (xp leaf) 19 (by decide +kernel) w
  have B := meet_sound (yp root) 39 (yp leaf) 0 (by decide +kernel) w
  rw [xp_at,xp_at] at A
  rw [yp_at,yp_at] at B
  have L := converges_shift (X (root.at w)) 58
  rw [A] at L
  have R := converges_shift (Y (root.at w)) 39
  rw [B] at R
  exact fun hx => R.mp ((converges_shift (Y (leaf.at w)) 0).mpr (P ((converges_shift (X (leaf.at w)) 19).mp (L.mpr hx))))
end ShadowBurdaDyadicSignedBridge19V2
