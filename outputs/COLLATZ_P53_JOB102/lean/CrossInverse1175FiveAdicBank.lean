import CrossInverse1175FiveAdicChoice
namespace CrossFiveAdicR6541
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000
def root : Prog := ⟨4199104787116096663,42071440246337175552⟩
def l : Prog := ⟨124558406160792403,1247968747541495808⟩
def r : Prog := ⟨41519468720264133,415989582513831936⟩
theorem bridge (w : Nat) (L : Transfer (l.at w)) (R : Transfer (r.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨1346749754404656653,13493281232954916864⟩ 16 (xp l) 30 (by decide +kernel) w
  have K := shift_meet (yp l) 7 (xp r) 7 (by decide +kernel) w
  have Q := shift_meet (yp r) 30 ⟨49879620533505802,499751156776108032⟩ 16 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at,xp_at] at K
  rw [yp_at] at Q
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (6541+65536*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    omega
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (6541+65536*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (6541+65536*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have G := A h
  have HH : Shadow1175Terminal1607V3.high.at (6541+65536*w)=(⟨1346749754404656653,13493281232954916864⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at]; omega
  have LL : Shadow1175Terminal1607V3.low.at (6541+65536*w)=(⟨49879620533505802,499751156776108032⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.low,Prog.at]; omega
  rw [HH] at G
  rw [LL] at B
  exact B (Q (R (K (L (H G)))))
theorem okl : checkLeaf l ∧ separate l ∧ JointGate92V7Last22Guard.AvoidGate l.a l.d ∧ AutoRank.high weights522 l.a l.d=1 := by decide +kernel
theorem pricel (k : Nat) : NewDown (root.at k) (l.at k) := by
  have P := AutoRank.upper weights522 l.a l.d k
  rw [okl.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*l.at k+1) P
  have K : newRank (l.at k)≤2*l.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,l,Prog.at] at H K ⊢
  omega
theorem payl (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (l.at k) := by
  have P : Transfer (l.at k) := by
    apply payExact okl.1 okl.2.1 (pricel k) (by simp only [l,Prog.at]; omega) okl.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [l,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [l,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [l,Prog.at] at e
      omega
  exact P
theorem okr : checkLeaf r ∧ separate r ∧ JointGate92V7Last22Guard.AvoidGate r.a r.d ∧ AutoRank.high weights522 r.a r.d=1 := by decide +kernel
theorem pricer (k : Nat) : NewDown (root.at k) (r.at k) := by
  have P := AutoRank.upper weights522 r.a r.d k
  rw [okr.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*r.at k+1) P
  have K : newRank (r.at k)≤2*r.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,r,Prog.at] at H K ⊢
  omega
theorem payr (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (r.at k) := by
  have P : Transfer (r.at k) := by
    apply payExact okr.1 okr.2.1 (pricer k) (by simp only [r,Prog.at]; omega) okr.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [r,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [CrossFiveAdicR6541.r,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [r,Prog.at] at e
      omega
  exact P
theorem pay (w : Nat) (get : Rest28Triple.Get (root.at w)) : Transfer (root.at w) := by
  exact bridge w (payl w get) (payr w get)
end CrossFiveAdicR6541

namespace CrossFiveAdicR7438
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000
def root : Prog := ⟨4774942218466262167,42071440246337175552⟩
def l : Prog := ⟨566558085491846419,4991874990165983232⟩
def r : Prog := ⟨283279042745923207,2495937495082991616⟩
theorem bridge (w : Nat) (L : Transfer (l.at w)) (R : Transfer (r.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨1531434099893556806,13493281232954916864⟩ 16 (xp l) 32 (by decide +kernel) w
  have K := shift_meet (yp l) 12 (xp r) 11 (by decide +kernel) w
  have Q := shift_meet (yp r) 31 ⟨56719781477539141,499751156776108032⟩ 16 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at,xp_at] at K
  rw [yp_at] at Q
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (7438+65536*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    omega
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (7438+65536*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (7438+65536*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have G := A h
  have HH : Shadow1175Terminal1607V3.high.at (7438+65536*w)=(⟨1531434099893556806,13493281232954916864⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at]; omega
  have LL : Shadow1175Terminal1607V3.low.at (7438+65536*w)=(⟨56719781477539141,499751156776108032⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.low,Prog.at]; omega
  rw [HH] at G
  rw [LL] at B
  exact B (Q (R (K (L (H G)))))
theorem okl : checkLeaf l ∧ separate l ∧ JointGate92V7Last22Guard.AvoidGate l.a l.d ∧ AutoRank.high weights522 l.a l.d=1 := by decide +kernel
theorem pricel (k : Nat) : NewDown (root.at k) (l.at k) := by
  have P := AutoRank.upper weights522 l.a l.d k
  rw [okl.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*l.at k+1) P
  have K : newRank (l.at k)≤2*l.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,l,Prog.at] at H K ⊢
  omega
theorem payl (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (l.at k) := by
  have P : Transfer (l.at k) := by
    apply payExact okl.1 okl.2.1 (pricel k) (by simp only [l,Prog.at]; omega) okl.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [l,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [l,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [l,Prog.at] at e
      omega
  exact P
theorem okr : checkLeaf r ∧ separate r ∧ JointGate92V7Last22Guard.AvoidGate r.a r.d ∧ AutoRank.high weights522 r.a r.d=1 := by decide +kernel
theorem pricer (k : Nat) : NewDown (root.at k) (r.at k) := by
  have P := AutoRank.upper weights522 r.a r.d k
  rw [okr.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*r.at k+1) P
  have K : newRank (r.at k)≤2*r.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,r,Prog.at] at H K ⊢
  omega
theorem payr (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (r.at k) := by
  have P : Transfer (r.at k) := by
    apply payExact okr.1 okr.2.1 (pricer k) (by simp only [r,Prog.at]; omega) okr.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [r,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [CrossFiveAdicR7438.r,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [r,Prog.at] at e
      omega
  exact P
theorem pay (w : Nat) (get : Rest28Triple.Get (root.at w)) : Transfer (root.at w) := by
  exact bridge w (payl w get) (payr w get)
end CrossFiveAdicR7438

namespace CrossFiveAdicR19205
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000
def root : Prog := ⟨12328876504639503511,42071440246337175552⟩
def l : Prog := ⟨121904174423315397,415989582513831936⟩
def r : Prog := ⟨91428130817486547,311992186885373952⟩
theorem bridge (w : Nat) (L : Transfer (l.at w)) (R : Transfer (r.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨3954155051251291589,13493281232954916864⟩ 16 (xp l) 30 (by decide +kernel) w
  have K := shift_meet (yp l) 12 (xp r) 10 (by decide +kernel) w
  have Q := shift_meet (yp r) 28 ⟨146450187083381170,499751156776108032⟩ 16 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at,xp_at] at K
  rw [yp_at] at Q
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (19205+65536*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    omega
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (19205+65536*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (19205+65536*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have G := A h
  have HH : Shadow1175Terminal1607V3.high.at (19205+65536*w)=(⟨3954155051251291589,13493281232954916864⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at]; omega
  have LL : Shadow1175Terminal1607V3.low.at (19205+65536*w)=(⟨146450187083381170,499751156776108032⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.low,Prog.at]; omega
  rw [HH] at G
  rw [LL] at B
  exact B (Q (R (K (L (H G)))))
theorem okl : checkLeaf l ∧ separate l ∧ JointGate92V7Last22Guard.AvoidGate l.a l.d ∧ AutoRank.high weights522 l.a l.d=1 := by decide +kernel
theorem pricel (k : Nat) : NewDown (root.at k) (l.at k) := by
  have P := AutoRank.upper weights522 l.a l.d k
  rw [okl.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*l.at k+1) P
  have K : newRank (l.at k)≤2*l.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,l,Prog.at] at H K ⊢
  omega
theorem payl (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (l.at k) := by
  have P : Transfer (l.at k) := by
    apply payExact okl.1 okl.2.1 (pricel k) (by simp only [l,Prog.at]; omega) okl.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [l,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [l,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [l,Prog.at] at e
      omega
  exact P
theorem okr : checkLeaf r ∧ separate r ∧ JointGate92V7Last22Guard.AvoidGate r.a r.d ∧ AutoRank.high weights522 r.a r.d=1 := by decide +kernel
theorem pricer (k : Nat) : NewDown (root.at k) (r.at k) := by
  have P := AutoRank.upper weights522 r.a r.d k
  rw [okr.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*r.at k+1) P
  have K : newRank (r.at k)≤2*r.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,r,Prog.at] at H K ⊢
  omega
theorem payr (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (r.at k) := by
  have P : Transfer (r.at k) := by
    apply payExact okr.1 okr.2.1 (pricer k) (by simp only [r,Prog.at]; omega) okr.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [r,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [CrossFiveAdicR19205.r,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [r,Prog.at] at e
      omega
  exact P
theorem pay (w : Nat) (get : Rest28Triple.Get (root.at w)) : Transfer (root.at w) := by
  exact bridge w (payl w get) (payr w get)
end CrossFiveAdicR19205

namespace CrossFiveAdicR21089
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000
def root : Prog := ⟨13538327698244533399,42071440246337175552⟩
def l : Prog := ⟨1070902874568171091,3327916660110655488⟩
def r : Prog := ⟨475956833141409373,1479074071160291328⟩
theorem bridge (w : Nat) (L : Transfer (l.at w)) (R : Transfer (r.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨4342053944117610305,13493281232954916864⟩ 16 (xp l) 33 (by decide +kernel) w
  have K := shift_meet (yp l) 10 (xp r) 12 (by decide +kernel) w
  have Q := shift_meet (yp r) 35 ⟨160816812745096678,499751156776108032⟩ 16 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at,xp_at] at K
  rw [yp_at] at Q
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (21089+65536*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    omega
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (21089+65536*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (21089+65536*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have G := A h
  have HH : Shadow1175Terminal1607V3.high.at (21089+65536*w)=(⟨4342053944117610305,13493281232954916864⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at]; omega
  have LL : Shadow1175Terminal1607V3.low.at (21089+65536*w)=(⟨160816812745096678,499751156776108032⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.low,Prog.at]; omega
  rw [HH] at G
  rw [LL] at B
  exact B (Q (R (K (L (H G)))))
theorem okl : checkLeaf l ∧ separate l ∧ JointGate92V7Last22Guard.AvoidGate l.a l.d ∧ AutoRank.high weights522 l.a l.d=1 := by decide +kernel
theorem pricel (k : Nat) : NewDown (root.at k) (l.at k) := by
  have P := AutoRank.upper weights522 l.a l.d k
  rw [okl.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*l.at k+1) P
  have K : newRank (l.at k)≤2*l.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,l,Prog.at] at H K ⊢
  omega
theorem payl (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (l.at k) := by
  have P : Transfer (l.at k) := by
    apply payExact okl.1 okl.2.1 (pricel k) (by simp only [l,Prog.at]; omega) okl.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [l,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [l,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [l,Prog.at] at e
      omega
  exact P
theorem okr : checkLeaf r ∧ separate r ∧ JointGate92V7Last22Guard.AvoidGate r.a r.d ∧ AutoRank.high weights522 r.a r.d=1 := by decide +kernel
theorem pricer (k : Nat) : NewDown (root.at k) (r.at k) := by
  have P := AutoRank.upper weights522 r.a r.d k
  rw [okr.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*r.at k+1) P
  have K : newRank (r.at k)≤2*r.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,r,Prog.at] at H K ⊢
  omega
theorem payr (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (r.at k) := by
  have P : Transfer (r.at k) := by
    apply payExact okr.1 okr.2.1 (pricer k) (by simp only [r,Prog.at]; omega) okr.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [r,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [CrossFiveAdicR21089.r,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [r,Prog.at] at e
      omega
  exact P
theorem pay (w : Nat) (get : Rest28Triple.Get (root.at w)) : Transfer (root.at w) := by
  exact bridge w (payl w get) (payr w get)
end CrossFiveAdicR21089

namespace CrossFiveAdicR25742
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000
def root : Prog := ⟨16525364006017465495,42071440246337175552⟩
def l : Prog := ⟨3231254614695327,8226356490141696⟩
def r : Prog := ⟨34466715890083495,87747802561511424⟩
theorem bridge (w : Nat) (L : Transfer (l.at w)) (R : Transfer (r.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨5300065381754012102,13493281232954916864⟩ 16 (xp l) 18 (by decide +kernel) w
  have K := shift_meet (yp l) 0 (xp r) 5 (by decide +kernel) w
  have Q := shift_meet (yp r) 23 ⟨196298717842741189,499751156776108032⟩ 16 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at,xp_at] at K
  rw [yp_at] at Q
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (25742+65536*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    omega
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (25742+65536*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (25742+65536*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have G := A h
  have HH : Shadow1175Terminal1607V3.high.at (25742+65536*w)=(⟨5300065381754012102,13493281232954916864⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at]; omega
  have LL : Shadow1175Terminal1607V3.low.at (25742+65536*w)=(⟨196298717842741189,499751156776108032⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.low,Prog.at]; omega
  rw [HH] at G
  rw [LL] at B
  exact B (Q (R (K (L (H G)))))
theorem okl : checkLeaf l ∧ separate l ∧ JointGate92V7Last22Guard.AvoidGate l.a l.d ∧ AutoRank.high weights522 l.a l.d=1 := by decide +kernel
theorem pricel (k : Nat) : NewDown (root.at k) (l.at k) := by
  have P := AutoRank.upper weights522 l.a l.d k
  rw [okl.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*l.at k+1) P
  have K : newRank (l.at k)≤2*l.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,l,Prog.at] at H K ⊢
  omega
theorem payl (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (l.at k) := by
  have P : Transfer (l.at k) := by
    apply payExact okl.1 okl.2.1 (pricel k) (by simp only [l,Prog.at]; omega) okl.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [l,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [l,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [l,Prog.at] at e
      omega
  exact P
theorem okr : checkLeaf r ∧ separate r ∧ JointGate92V7Last22Guard.AvoidGate r.a r.d ∧ AutoRank.high weights522 r.a r.d=1 := by decide +kernel
theorem pricer (k : Nat) : NewDown (root.at k) (r.at k) := by
  have P := AutoRank.upper weights522 r.a r.d k
  rw [okr.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*r.at k+1) P
  have K : newRank (r.at k)≤2*r.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,r,Prog.at] at H K ⊢
  omega
theorem payr (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (r.at k) := by
  have P : Transfer (r.at k) := by
    apply payExact okr.1 okr.2.1 (pricer k) (by simp only [r,Prog.at]; omega) okr.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [r,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [CrossFiveAdicR25742.r,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [r,Prog.at] at e
      omega
  exact P
theorem pay (w : Nat) (get : Rest28Triple.Get (root.at w)) : Transfer (root.at w) := by
  exact bridge w (payl w get) (payr w get)
end CrossFiveAdicR25742

namespace CrossFiveAdicR27720
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000
def root : Prog := ⟨17795159367456291991,42071440246337175552⟩
def l : Prog := ⟨70460716556015157,166583718925369344⟩
def r : Prog := ⟨375790488298747507,888446500935303168⟩
theorem bridge (w : Nat) (L : Transfer (l.at w)) (R : Transfer (r.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨5707318041037227824,13493281232954916864⟩ 16 (xp l) 16 (by decide +kernel) w
  have K := shift_meet (yp l) 0 (xp r) 4 (by decide +kernel) w
  have Q := shift_meet (yp r) 20 ⟨211382149668045475,499751156776108032⟩ 16 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at,xp_at] at K
  rw [yp_at] at Q
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (27720+65536*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    omega
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (27720+65536*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (27720+65536*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have G := A h
  have HH : Shadow1175Terminal1607V3.high.at (27720+65536*w)=(⟨5707318041037227824,13493281232954916864⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at]; omega
  have LL : Shadow1175Terminal1607V3.low.at (27720+65536*w)=(⟨211382149668045475,499751156776108032⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.low,Prog.at]; omega
  rw [HH] at G
  rw [LL] at B
  exact B (Q (R (K (L (H G)))))
theorem okl : checkLeaf l ∧ separate l ∧ JointGate92V7Last22Guard.AvoidGate l.a l.d ∧ AutoRank.high weights522 l.a l.d=1 := by decide +kernel
theorem pricel (k : Nat) : NewDown (root.at k) (l.at k) := by
  have P := AutoRank.upper weights522 l.a l.d k
  rw [okl.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*l.at k+1) P
  have K : newRank (l.at k)≤2*l.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,l,Prog.at] at H K ⊢
  omega
theorem payl (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (l.at k) := by
  have P : Transfer (l.at k) := by
    apply payExact okl.1 okl.2.1 (pricel k) (by simp only [l,Prog.at]; omega) okl.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [l,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [l,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [l,Prog.at] at e
      omega
  exact P
theorem okr : checkLeaf r ∧ separate r ∧ JointGate92V7Last22Guard.AvoidGate r.a r.d ∧ AutoRank.high weights522 r.a r.d=1 := by decide +kernel
theorem pricer (k : Nat) : NewDown (root.at k) (r.at k) := by
  have P := AutoRank.upper weights522 r.a r.d k
  rw [okr.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*r.at k+1) P
  have K : newRank (r.at k)≤2*r.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,r,Prog.at] at H K ⊢
  omega
theorem payr (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (r.at k) := by
  have P : Transfer (r.at k) := by
    apply payExact okr.1 okr.2.1 (pricer k) (by simp only [r,Prog.at]; omega) okr.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [r,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [CrossFiveAdicR27720.r,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [r,Prog.at] at e
      omega
  exact P
theorem pay (w : Nat) (get : Rest28Triple.Get (root.at w)) : Transfer (root.at w) := by
  exact bridge w (payl w get) (payr w get)
end CrossFiveAdicR27720

namespace CrossFiveAdicR35457
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000
def root : Prog := ⟨22761997947563572375,42071440246337175552⟩
def l : Prog := ⟨47474374305078057,87747802561511424⟩
def r : Prog := ⟨253196662960416307,467988280328060928⟩
theorem bridge (w : Nat) (L : Transfer (l.at w)) (R : Transfer (r.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨7300297730053527137,13493281232954916864⟩ 16 (xp l) 23 (by decide +kernel) w
  have K := shift_meet (yp l) 0 (xp r) 4 (by decide +kernel) w
  have Q := shift_meet (yp r) 27 ⟨270381397409389894,499751156776108032⟩ 16 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at,xp_at] at K
  rw [yp_at] at Q
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (35457+65536*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    omega
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (35457+65536*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (35457+65536*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have G := A h
  have HH : Shadow1175Terminal1607V3.high.at (35457+65536*w)=(⟨7300297730053527137,13493281232954916864⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at]; omega
  have LL : Shadow1175Terminal1607V3.low.at (35457+65536*w)=(⟨270381397409389894,499751156776108032⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.low,Prog.at]; omega
  rw [HH] at G
  rw [LL] at B
  exact B (Q (R (K (L (H G)))))
theorem okl : checkLeaf l ∧ separate l ∧ JointGate92V7Last22Guard.AvoidGate l.a l.d ∧ AutoRank.high weights522 l.a l.d=1 := by decide +kernel
theorem pricel (k : Nat) : NewDown (root.at k) (l.at k) := by
  have P := AutoRank.upper weights522 l.a l.d k
  rw [okl.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*l.at k+1) P
  have K : newRank (l.at k)≤2*l.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,l,Prog.at] at H K ⊢
  omega
theorem payl (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (l.at k) := by
  have P : Transfer (l.at k) := by
    apply payExact okl.1 okl.2.1 (pricel k) (by simp only [l,Prog.at]; omega) okl.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [l,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [l,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [l,Prog.at] at e
      omega
  exact P
theorem okr : checkLeaf r ∧ separate r ∧ JointGate92V7Last22Guard.AvoidGate r.a r.d ∧ AutoRank.high weights522 r.a r.d=1 := by decide +kernel
theorem pricer (k : Nat) : NewDown (root.at k) (r.at k) := by
  have P := AutoRank.upper weights522 r.a r.d k
  rw [okr.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*r.at k+1) P
  have K : newRank (r.at k)≤2*r.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,r,Prog.at] at H K ⊢
  omega
theorem payr (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (r.at k) := by
  have P : Transfer (r.at k) := by
    apply payExact okr.1 okr.2.1 (pricer k) (by simp only [r,Prog.at]; omega) okr.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [r,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [CrossFiveAdicR35457.r,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [r,Prog.at] at e
      omega
  exact P
theorem pay (w : Nat) (get : Rest28Triple.Get (root.at w)) : Transfer (root.at w) := by
  exact bridge w (payl w get) (payr w get)
end CrossFiveAdicR35457

namespace CrossFiveAdicR37816
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000
def root : Prog := ⟨24276379776498957463,42071440246337175552⟩
def l : Prog := ⟨284488825505847159,493024690386763776⟩
def r : Prog := ⟨2560399429552624437,4437222213480873984⟩
theorem bridge (w : Nat) (L : Transfer (l.at w)) (R : Transfer (r.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨7785994910664804128,13493281232954916864⟩ 16 (xp l) 35 (by decide +kernel) w
  have K := shift_meet (yp l) 0 (xp r) 0 (by decide +kernel) w
  have Q := shift_meet (yp r) 35 ⟨288370181876474227,499751156776108032⟩ 16 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at,xp_at] at K
  rw [yp_at] at Q
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (37816+65536*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    omega
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (37816+65536*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (37816+65536*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have G := A h
  have HH : Shadow1175Terminal1607V3.high.at (37816+65536*w)=(⟨7785994910664804128,13493281232954916864⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at]; omega
  have LL : Shadow1175Terminal1607V3.low.at (37816+65536*w)=(⟨288370181876474227,499751156776108032⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.low,Prog.at]; omega
  rw [HH] at G
  rw [LL] at B
  exact B (Q (R (K (L (H G)))))
theorem okl : checkLeaf l ∧ separate l ∧ JointGate92V7Last22Guard.AvoidGate l.a l.d ∧ AutoRank.high weights522 l.a l.d=1 := by decide +kernel
theorem pricel (k : Nat) : NewDown (root.at k) (l.at k) := by
  have P := AutoRank.upper weights522 l.a l.d k
  rw [okl.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*l.at k+1) P
  have K : newRank (l.at k)≤2*l.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,l,Prog.at] at H K ⊢
  omega
theorem payl (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (l.at k) := by
  have P : Transfer (l.at k) := by
    apply payExact okl.1 okl.2.1 (pricel k) (by simp only [l,Prog.at]; omega) okl.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [l,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [l,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [l,Prog.at] at e
      omega
  exact P
theorem okr : checkLeaf r ∧ separate r ∧ JointGate92V7Last22Guard.AvoidGate r.a r.d ∧ AutoRank.high weights522 r.a r.d=1 := by decide +kernel
theorem pricer (k : Nat) : NewDown (root.at k) (r.at k) := by
  have P := AutoRank.upper weights522 r.a r.d k
  rw [okr.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*r.at k+1) P
  have K : newRank (r.at k)≤2*r.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,r,Prog.at] at H K ⊢
  omega
theorem payr (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (r.at k) := by
  have P : Transfer (r.at k) := by
    apply payExact okr.1 okr.2.1 (pricer k) (by simp only [r,Prog.at]; omega) okr.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [r,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [CrossFiveAdicR37816.r,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [r,Prog.at] at e
      omega
  exact P
theorem pay (w : Nat) (get : Rest28Triple.Get (root.at w)) : Transfer (root.at w) := by
  exact bridge w (payl w get) (payr w get)
end CrossFiveAdicR37816

namespace CrossFiveAdicR39012
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000
def root : Prog := ⟨25044163018299178135,42071440246337175552⟩
def l : Prog := ⟨1671496109650277791,2807929681968365568⟩
def r : Prog := ⟨1114330739766851859,1871953121312243712⟩
theorem bridge (w : Nat) (L : Transfer (l.at w)) (R : Transfer (r.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨8032240704650004332,13493281232954916864⟩ 16 (xp l) 28 (by decide +kernel) w
  have K := shift_meet (yp l) 10 (xp r) 11 (by decide +kernel) w
  have Q := shift_meet (yp r) 29 ⟨297490396468518679,499751156776108032⟩ 16 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at,xp_at] at K
  rw [yp_at] at Q
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (39012+65536*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    omega
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (39012+65536*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (39012+65536*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have G := A h
  have HH : Shadow1175Terminal1607V3.high.at (39012+65536*w)=(⟨8032240704650004332,13493281232954916864⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at]; omega
  have LL : Shadow1175Terminal1607V3.low.at (39012+65536*w)=(⟨297490396468518679,499751156776108032⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.low,Prog.at]; omega
  rw [HH] at G
  rw [LL] at B
  exact B (Q (R (K (L (H G)))))
theorem okl : checkLeaf l ∧ separate l ∧ JointGate92V7Last22Guard.AvoidGate l.a l.d ∧ AutoRank.high weights522 l.a l.d=1 := by decide +kernel
theorem pricel (k : Nat) : NewDown (root.at k) (l.at k) := by
  have P := AutoRank.upper weights522 l.a l.d k
  rw [okl.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*l.at k+1) P
  have K : newRank (l.at k)≤2*l.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,l,Prog.at] at H K ⊢
  omega
theorem payl (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (l.at k) := by
  have P : Transfer (l.at k) := by
    apply payExact okl.1 okl.2.1 (pricel k) (by simp only [l,Prog.at]; omega) okl.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [l,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [l,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [l,Prog.at] at e
      omega
  exact P
theorem okr : checkLeaf r ∧ separate r ∧ JointGate92V7Last22Guard.AvoidGate r.a r.d ∧ AutoRank.high weights522 r.a r.d=1 := by decide +kernel
theorem pricer (k : Nat) : NewDown (root.at k) (r.at k) := by
  have P := AutoRank.upper weights522 r.a r.d k
  rw [okr.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*r.at k+1) P
  have K : newRank (r.at k)≤2*r.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,r,Prog.at] at H K ⊢
  omega
theorem payr (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (r.at k) := by
  have P : Transfer (r.at k) := by
    apply payExact okr.1 okr.2.1 (pricer k) (by simp only [r,Prog.at]; omega) okr.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [r,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [CrossFiveAdicR39012.r,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [r,Prog.at] at e
      omega
  exact P
theorem pay (w : Nat) (get : Rest28Triple.Get (root.at w)) : Transfer (root.at w) := by
  exact bridge w (payl w get) (payr w get)
end CrossFiveAdicR39012

namespace CrossFiveAdicR42208
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000
def root : Prog := ⟨27095864724648262807,42071440246337175552⟩
def l : Prog := ⟨1808430668725761439,2807929681968365568⟩
def r : Prog := ⟨190732922092170151,296148833645101056⟩
theorem bridge (w : Nat) (L : Transfer (l.at w)) (R : Transfer (r.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨8690268762824502536,13493281232954916864⟩ 16 (xp l) 28 (by decide +kernel) w
  have K := shift_meet (yp l) 10 (xp r) 2 (by decide +kernel) w
  have Q := shift_meet (yp r) 20 ⟨321861806030537131,499751156776108032⟩ 16 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at,xp_at] at K
  rw [yp_at] at Q
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (42208+65536*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    omega
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (42208+65536*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (42208+65536*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have G := A h
  have HH : Shadow1175Terminal1607V3.high.at (42208+65536*w)=(⟨8690268762824502536,13493281232954916864⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at]; omega
  have LL : Shadow1175Terminal1607V3.low.at (42208+65536*w)=(⟨321861806030537131,499751156776108032⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.low,Prog.at]; omega
  rw [HH] at G
  rw [LL] at B
  exact B (Q (R (K (L (H G)))))
theorem okl : checkLeaf l ∧ separate l ∧ JointGate92V7Last22Guard.AvoidGate l.a l.d ∧ AutoRank.high weights522 l.a l.d=1 := by decide +kernel
theorem pricel (k : Nat) : NewDown (root.at k) (l.at k) := by
  have P := AutoRank.upper weights522 l.a l.d k
  rw [okl.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*l.at k+1) P
  have K : newRank (l.at k)≤2*l.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,l,Prog.at] at H K ⊢
  omega
theorem payl (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (l.at k) := by
  have P : Transfer (l.at k) := by
    apply payExact okl.1 okl.2.1 (pricel k) (by simp only [l,Prog.at]; omega) okl.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [l,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [l,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [l,Prog.at] at e
      omega
  exact P
theorem okr : checkLeaf r ∧ separate r ∧ JointGate92V7Last22Guard.AvoidGate r.a r.d ∧ AutoRank.high weights522 r.a r.d=1 := by decide +kernel
theorem pricer (k : Nat) : NewDown (root.at k) (r.at k) := by
  have P := AutoRank.upper weights522 r.a r.d k
  rw [okr.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*r.at k+1) P
  have K : newRank (r.at k)≤2*r.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,r,Prog.at] at H K ⊢
  omega
theorem payr (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (r.at k) := by
  have P : Transfer (r.at k) := by
    apply payExact okr.1 okr.2.1 (pricer k) (by simp only [r,Prog.at]; omega) okr.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [r,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [CrossFiveAdicR42208.r,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [r,Prog.at] at e
      omega
  exact P
theorem pay (w : Nat) (get : Rest28Triple.Get (root.at w)) : Transfer (root.at w) := by
  exact bridge w (payl w get) (payr w get)
end CrossFiveAdicR42208

namespace CrossFiveAdicR45942
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000
def root : Prog := ⟨29492940497960991895,42071440246337175552⟩
def l : Prog := ⟨2073722378762882239,2958148142320582656⟩
def r : Prog := ⟨3499406514162363777,4991874990165983232⟩
theorem bridge (w : Nat) (L : Transfer (l.at w)) (R : Transfer (r.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨9459066250065921902,13493281232954916864⟩ 16 (xp l) 36 (by decide +kernel) w
  have K := shift_meet (yp l) 12 (xp r) 8 (by decide +kernel) w
  have Q := shift_meet (yp r) 32 ⟨350335787039478589,499751156776108032⟩ 16 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at,xp_at] at K
  rw [yp_at] at Q
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (45942+65536*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    omega
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (45942+65536*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (45942+65536*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have G := A h
  have HH : Shadow1175Terminal1607V3.high.at (45942+65536*w)=(⟨9459066250065921902,13493281232954916864⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at]; omega
  have LL : Shadow1175Terminal1607V3.low.at (45942+65536*w)=(⟨350335787039478589,499751156776108032⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.low,Prog.at]; omega
  rw [HH] at G
  rw [LL] at B
  exact B (Q (R (K (L (H G)))))
theorem okl : checkLeaf l ∧ separate l ∧ JointGate92V7Last22Guard.AvoidGate l.a l.d ∧ AutoRank.high weights522 l.a l.d=1 := by decide +kernel
theorem pricel (k : Nat) : NewDown (root.at k) (l.at k) := by
  have P := AutoRank.upper weights522 l.a l.d k
  rw [okl.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*l.at k+1) P
  have K : newRank (l.at k)≤2*l.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,l,Prog.at] at H K ⊢
  omega
theorem payl (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (l.at k) := by
  have P : Transfer (l.at k) := by
    apply payExact okl.1 okl.2.1 (pricel k) (by simp only [l,Prog.at]; omega) okl.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [l,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [l,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [l,Prog.at] at e
      omega
  exact P
theorem okr : checkLeaf r ∧ separate r ∧ JointGate92V7Last22Guard.AvoidGate r.a r.d ∧ AutoRank.high weights522 r.a r.d=1 := by decide +kernel
theorem pricer (k : Nat) : NewDown (root.at k) (r.at k) := by
  have P := AutoRank.upper weights522 r.a r.d k
  rw [okr.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*r.at k+1) P
  have K : newRank (r.at k)≤2*r.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,r,Prog.at] at H K ⊢
  omega
theorem payr (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (r.at k) := by
  have P : Transfer (r.at k) := by
    apply payExact okr.1 okr.2.1 (pricer k) (by simp only [r,Prog.at]; omega) okr.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [r,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [CrossFiveAdicR45942.r,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [r,Prog.at] at e
      omega
  exact P
theorem pay (w : Nat) (get : Rest28Triple.Get (root.at w)) : Transfer (root.at w) := by
  exact bridge w (payl w get) (payr w get)
end CrossFiveAdicR45942

namespace CrossFiveAdicR56068
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000
def root : Prog := ⟨35993419683971890327,42071440246337175552⟩
def l : Prog := ⟨2402270777857865119,2807929681968365568⟩
def r : Prog := ⟨1601513851905243411,1871953121312243712⟩
theorem bridge (w : Nat) (L : Transfer (l.at w)) (R : Transfer (r.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨11543919853656337676,13493281232954916864⟩ 16 (xp l) 28 (by decide +kernel) w
  have K := shift_meet (yp l) 10 (xp r) 11 (by decide +kernel) w
  have Q := shift_meet (yp r) 29 ⟨427552587172456951,499751156776108032⟩ 16 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at,xp_at] at K
  rw [yp_at] at Q
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (56068+65536*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    omega
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (56068+65536*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (56068+65536*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have G := A h
  have HH : Shadow1175Terminal1607V3.high.at (56068+65536*w)=(⟨11543919853656337676,13493281232954916864⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at]; omega
  have LL : Shadow1175Terminal1607V3.low.at (56068+65536*w)=(⟨427552587172456951,499751156776108032⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.low,Prog.at]; omega
  rw [HH] at G
  rw [LL] at B
  exact B (Q (R (K (L (H G)))))
theorem okl : checkLeaf l ∧ separate l ∧ JointGate92V7Last22Guard.AvoidGate l.a l.d ∧ AutoRank.high weights522 l.a l.d=1 := by decide +kernel
theorem pricel (k : Nat) : NewDown (root.at k) (l.at k) := by
  have P := AutoRank.upper weights522 l.a l.d k
  rw [okl.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*l.at k+1) P
  have K : newRank (l.at k)≤2*l.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,l,Prog.at] at H K ⊢
  omega
theorem payl (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (l.at k) := by
  have P : Transfer (l.at k) := by
    apply payExact okl.1 okl.2.1 (pricel k) (by simp only [l,Prog.at]; omega) okl.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [l,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [l,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [l,Prog.at] at e
      omega
  exact P
theorem okr : checkLeaf r ∧ separate r ∧ JointGate92V7Last22Guard.AvoidGate r.a r.d ∧ AutoRank.high weights522 r.a r.d=1 := by decide +kernel
theorem pricer (k : Nat) : NewDown (root.at k) (r.at k) := by
  have P := AutoRank.upper weights522 r.a r.d k
  rw [okr.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*r.at k+1) P
  have K : newRank (r.at k)≤2*r.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,r,Prog.at] at H K ⊢
  omega
theorem payr (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (r.at k) := by
  have P : Transfer (r.at k) := by
    apply payExact okr.1 okr.2.1 (pricer k) (by simp only [r,Prog.at]; omega) okr.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [r,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [CrossFiveAdicR56068.r,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [r,Prog.at] at e
      omega
  exact P
theorem pay (w : Nat) (get : Rest28Triple.Get (root.at w)) : Transfer (root.at w) := by
  exact bridge w (payl w get) (payr w get)
end CrossFiveAdicR56068

namespace CrossFiveAdicR60688
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000
def root : Prog := ⟨38959271337079766167,42071440246337175552⟩
def l : Prog := ⟨2600217480901899679,2807929681968365568⟩
def r : Prog := ⟨274241687438872231,296148833645101056⟩
theorem bridge (w : Nat) (L : Transfer (l.at w)) (R : Transfer (r.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨12495136883933616056,13493281232954916864⟩ 16 (xp l) 28 (by decide +kernel) w
  have K := shift_meet (yp l) 10 (xp r) 2 (by decide +kernel) w
  have Q := shift_meet (yp r) 20 ⟨462782847553096891,499751156776108032⟩ 16 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at,xp_at] at K
  rw [yp_at] at Q
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (60688+65536*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    omega
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (60688+65536*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (60688+65536*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have G := A h
  have HH : Shadow1175Terminal1607V3.high.at (60688+65536*w)=(⟨12495136883933616056,13493281232954916864⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at]; omega
  have LL : Shadow1175Terminal1607V3.low.at (60688+65536*w)=(⟨462782847553096891,499751156776108032⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.low,Prog.at]; omega
  rw [HH] at G
  rw [LL] at B
  exact B (Q (R (K (L (H G)))))
theorem okl : checkLeaf l ∧ separate l ∧ JointGate92V7Last22Guard.AvoidGate l.a l.d ∧ AutoRank.high weights522 l.a l.d=1 := by decide +kernel
theorem pricel (k : Nat) : NewDown (root.at k) (l.at k) := by
  have P := AutoRank.upper weights522 l.a l.d k
  rw [okl.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*l.at k+1) P
  have K : newRank (l.at k)≤2*l.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,l,Prog.at] at H K ⊢
  omega
theorem payl (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (l.at k) := by
  have P : Transfer (l.at k) := by
    apply payExact okl.1 okl.2.1 (pricel k) (by simp only [l,Prog.at]; omega) okl.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [l,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [l,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [l,Prog.at] at e
      omega
  exact P
theorem okr : checkLeaf r ∧ separate r ∧ JointGate92V7Last22Guard.AvoidGate r.a r.d ∧ AutoRank.high weights522 r.a r.d=1 := by decide +kernel
theorem pricer (k : Nat) : NewDown (root.at k) (r.at k) := by
  have P := AutoRank.upper weights522 r.a r.d k
  rw [okr.2.2.2] at P
  have L := Nat.mul_le_mul_right (2*r.at k+1) P
  have K : newRank (r.at k)≤2*r.at k+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*root.at k+1)
    (AutoRank.baseBound (fun g => decide ((root.at k)%g.m=g.r)) weights522)
  have H : 2*root.at k+1≤newRank (root.at k) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  unfold NewDown
  simp only [root,r,Prog.at] at H K ⊢
  omega
theorem payr (k : Nat) (get : Rest28Triple.Get (root.at k)) : Transfer (r.at k) := by
  have P : Transfer (r.at k) := by
    apply payExact okr.1 okr.2.1 (pricer k) (by simp only [r,Prog.at]; omega) okr.2.2.1 get
    · rintro ⟨v,e,_⟩
      unfold Phase1107GuardedCandidate.a at e
      simp only [r,Prog.at] at e
      omega
    · rintro ⟨r,rm,v,e,_⟩
      have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows r rm)
      have he : Phase1107AdaptiveNet.val r v%49152=1107 := by
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
        simp
      rw [←e] at he
      simp only [CrossFiveAdicR60688.r,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [r,Prog.at] at e
      omega
  exact P
theorem pay (w : Nat) (get : Rest28Triple.Get (root.at w)) : Transfer (root.at w) := by
  exact bridge w (payl w get) (payr w get)
end CrossFiveAdicR60688

