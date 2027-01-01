import DifferenceFourCrossInverse27V2
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000

namespace CrossInverseV8R2V2
def leaf : Prog := ⟨3158922748638567987,12635683568857645056⟩
def hi : Prog := ⟨112571042628087572,450283905890997363⟩
def lo : Prog := ⟨37523680876029191,150094635296999121⟩
def root : Prog := ⟨84142929941483388055,336571521970697404416⟩
theorem bridge (w : Nat) (P : Transfer (leaf.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨300189447008233525,1200757082375992968⟩ 3 (xp leaf) 27 (by decide +kernel) w
  have L := shift_meet (yp leaf) 27 ⟨100063149002744509,400252360791997656⟩ 3 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at] at L
  have H' : Converges (3*Shadow1175Inverse1607.z.at (2+8*w)-2) → Converges (X (leaf.at w)) := by
    rw [show 3*Shadow1175Inverse1607.z.at (2+8*w)-2= (⟨300189447008233525,1200757082375992968⟩ : Prog).at w by dsimp [Prog.at,Shadow1175Inverse1607.z]; omega]
    exact H
  have L' : Converges (Y (leaf.at w)) → Converges (Shadow1175Inverse1607.z.at (2+8*w)) := by
    rw [show Shadow1175Inverse1607.z.at (2+8*w)= (⟨100063149002744509,400252360791997656⟩ : Prog).at w by dsimp [Prog.at,Shadow1175Inverse1607.z]; omega]
    exact L
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (65536*(2+8*w)) := by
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
end CrossInverseV8R2V2

namespace CrossInverseV8R3V2
def leaf : Prog := ⟨1776893698029665107,4738381338321616896⟩
def hi : Prog := ⟨506569592593386728,1350851717672992089⟩
def lo : Prog := ⟨18761836762718027,50031545098999707⟩
def root : Prog := ⟨126214370187820563607,336571521970697404416⟩
theorem bridge (w : Nat) (P : Transfer (leaf.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨450284082305232646,1200757082375992968⟩ 3 (xp leaf) 24 (by decide +kernel) w
  have L := shift_meet (yp leaf) 24 ⟨150094694101744216,400252360791997656⟩ 3 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at] at L
  have H' : Converges (3*Shadow1175Inverse1607.z.at (3+8*w)-2) → Converges (X (leaf.at w)) := by
    rw [show 3*Shadow1175Inverse1607.z.at (3+8*w)-2= (⟨450284082305232646,1200757082375992968⟩ : Prog).at w by dsimp [Prog.at,Shadow1175Inverse1607.z]; omega]
    exact H
  have L' : Converges (Y (leaf.at w)) → Converges (Shadow1175Inverse1607.z.at (3+8*w)) := by
    rw [show Shadow1175Inverse1607.z.at (3+8*w)= (⟨150094694101744216,400252360791997656⟩ : Prog).at w by dsimp [Prog.at,Shadow1175Inverse1607.z]; omega]
    exact L
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (65536*(3+8*w)) := by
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
end CrossInverseV8R3V2

namespace CrossInverseV8R4V2
def leaf : Prog := ⟨6317843640852979251,12635683568857645056⟩
def hi : Prog := ⟨2026278171907532216,4052555153018976267⟩
def lo : Prog := ⟨225142019100836914,450283905890997363⟩
def root : Prog := ⟨168285810434157739159,336571521970697404416⟩
theorem bridge (w : Nat) (P : Transfer (leaf.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨600378717602231767,1200757082375992968⟩ 3 (xp leaf) 27 (by decide +kernel) w
  have L := shift_meet (yp leaf) 27 ⟨200126239200743923,400252360791997656⟩ 3 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at] at L
  have H' : Converges (3*Shadow1175Inverse1607.z.at (4+8*w)-2) → Converges (X (leaf.at w)) := by
    rw [show 3*Shadow1175Inverse1607.z.at (4+8*w)-2= (⟨600378717602231767,1200757082375992968⟩ : Prog).at w by dsimp [Prog.at,Shadow1175Inverse1607.z]; omega]
    exact H
  have L' : Converges (Y (leaf.at w)) → Converges (Shadow1175Inverse1607.z.at (4+8*w)) := by
    rw [show Shadow1175Inverse1607.z.at (4+8*w)= (⟨200126239200743923,400252360791997656⟩ : Prog).at w by dsimp [Prog.at,Shadow1175Inverse1607.z]; omega]
    exact L
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (65536*(4+8*w)) := by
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
end CrossInverseV8R4V2

namespace CrossInverseV8R6V2
def leaf : Prog := ⟨3553786699900271443,4738381338321616896⟩
def hi : Prog := ⟨1013138986720758761,1350851717672992089⟩
def lo : Prog := ⟨337712995573586255,450283905890997363⟩
def root : Prog := ⟨252428690926832090263,336571521970697404416⟩
theorem bridge (w : Nat) (P : Transfer (leaf.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨900567988196230009,1200757082375992968⟩ 3 (xp leaf) 24 (by decide +kernel) w
  have L := shift_meet (yp leaf) 24 ⟨300189329398743337,400252360791997656⟩ 3 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at] at L
  have H' : Converges (3*Shadow1175Inverse1607.z.at (6+8*w)-2) → Converges (X (leaf.at w)) := by
    rw [show 3*Shadow1175Inverse1607.z.at (6+8*w)-2= (⟨900567988196230009,1200757082375992968⟩ : Prog).at w by dsimp [Prog.at,Shadow1175Inverse1607.z]; omega]
    exact H
  have L' : Converges (Y (leaf.at w)) → Converges (Shadow1175Inverse1607.z.at (6+8*w)) := by
    rw [show Shadow1175Inverse1607.z.at (6+8*w)= (⟨300189329398743337,400252360791997656⟩ : Prog).at w by dsimp [Prog.at,Shadow1175Inverse1607.z]; omega]
    exact L
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (65536*(6+8*w)) := by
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
end CrossInverseV8R6V2

namespace CrossInverseV8R7V2
def leaf : Prog := ⟨4146084367190473555,4738381338321616896⟩
def hi : Prog := ⟨393998483809960924,450283905890997363⟩
def lo : Prog := ⟨131332827936653642,150094635296999121⟩
def root : Prog := ⟨294500131173169265815,336571521970697404416⟩
theorem bridge (w : Nat) (P : Transfer (leaf.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨1050662623493229130,1200757082375992968⟩ 3 (xp leaf) 24 (by decide +kernel) w
  have L := shift_meet (yp leaf) 24 ⟨350220874497743044,400252360791997656⟩ 3 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at] at L
  have H' : Converges (3*Shadow1175Inverse1607.z.at (7+8*w)-2) → Converges (X (leaf.at w)) := by
    rw [show 3*Shadow1175Inverse1607.z.at (7+8*w)-2= (⟨1050662623493229130,1200757082375992968⟩ : Prog).at w by dsimp [Prog.at,Shadow1175Inverse1607.z]; omega]
    exact H
  have L' : Converges (Y (leaf.at w)) → Converges (Shadow1175Inverse1607.z.at (7+8*w)) := by
    rw [show Shadow1175Inverse1607.z.at (7+8*w)= (⟨350220874497743044,400252360791997656⟩ : Prog).at w by dsimp [Prog.at,Shadow1175Inverse1607.z]; omega]
    exact L
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (65536*(7+8*w)) := by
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
end CrossInverseV8R7V2
