import DifferenceFourCrossInverse27V2
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000

namespace CrossInverseV8R1Final
def leaf : Prog := ⟨1403966491138988755,11231718727873462272⟩
def hi : Prog := ⟨56285554391712902,450283905890997363⟩
def lo : Prog := ⟨18761851463904301,150094635296999121⟩
def root : Prog := ⟨42071489695146212503,336571521970697404416⟩
theorem bridge (w : Nat) (P : Transfer (leaf.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨150094811711234404,1200757082375992968⟩ 3 (xp leaf) 30 (by decide +kernel) w
  have L := shift_meet (yp leaf) 30 ⟨50031603903744802,400252360791997656⟩ 3 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at] at L
  have H' : Converges (3*Shadow1175Inverse1607.z.at (1+8*w)-2) → Converges (X (leaf.at w)) := by
    rw [show 3*Shadow1175Inverse1607.z.at (1+8*w)-2= (⟨150094811711234404,1200757082375992968⟩ : Prog).at w by dsimp [Prog.at,Shadow1175Inverse1607.z]; omega]
    exact H
  have L' : Converges (Y (leaf.at w)) → Converges (Shadow1175Inverse1607.z.at (1+8*w)) := by
    rw [show Shadow1175Inverse1607.z.at (1+8*w)= (⟨50031603903744802,400252360791997656⟩ : Prog).at w by dsimp [Prog.at,Shadow1175Inverse1607.z]; omega]
    exact L
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (65536*(1+8*w)) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    omega
  rw [E]
  exact Shadow1175DifferenceFourProgression.bridge _ (fun h => L' (P (H' h)))
theorem ok : checkLeaf leaf ∧ separate leaf ∧ JointGate92V7Last22Guard.AvoidGate leaf.a leaf.d ∧ AutoRank.high weights522 leaf.a leaf.d=1 := by decide +kernel
theorem price (k : Nat) : NewDown (root.at k) (leaf.at k) := by
  have P := AutoRank.upper weights522 leaf.a leaf.d k
  rw [ok.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*leaf.at k+1) P
  have K : newRank (leaf.at k)≤2*leaf.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,leaf,Prog.at] at H K ⊢
  omega
theorem pay (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (root.at k) := by
  have P : Transfer (leaf.at k) := by
    apply payExact ok.1 ok.2.1 (price k) (by simp only [leaf,Prog.at]; omega) ok.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [leaf,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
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
  exact bridge k P
end CrossInverseV8R1Final
