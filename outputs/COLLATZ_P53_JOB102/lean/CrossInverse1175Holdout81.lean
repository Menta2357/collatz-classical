import CrossInverse1175AdjacentAdaptiveV2
namespace CrossInverse1175Holdout81
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000
def root : Prog := ⟨52048146623265943,42071440246337175552⟩
def l : Prog := ⟨3473794453890463,2807929681968365568⟩
def r : Prog := ⟨2315862969260307,1871953121312243712⟩
theorem bridge (w : Nat) (L : Transfer (l.at w)) (R : Transfer (r.at w)) : Transfer (root.at w) := by
  have H := shift_meet ⟨16693041073224113,13493281232954916864⟩ 16 (xp l) 28 (by decide +kernel) w
  have K := shift_meet (yp l) 10 (xp r) 11 (by decide +kernel) w
  have Q := shift_meet (yp r) 29 ⟨618260780489782,499751156776108032⟩ 16 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at,xp_at] at K
  rw [yp_at] at Q
  have E : root.at w=Shadow1175Cut19BarrierV2.root.at (81+65536*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    omega
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (81+65536*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (81+65536*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have G := A h
  have HH : Shadow1175Terminal1607V3.high.at (81+65536*w)=(⟨16693041073224113,13493281232954916864⟩ : Prog).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at]; omega
  have LL : Shadow1175Terminal1607V3.low.at (81+65536*w)=(⟨618260780489782,499751156776108032⟩ : Prog).at w := by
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
      simp only [CrossInverse1175Holdout81.r,Prog.at] at he
      omega
    · rintro ⟨v,_,_,e⟩
      unfold NineCRT.origin NineCRT.idx at e
      simp only [r,Prog.at] at e
      omega
  exact P
theorem pay (w : Nat) (get : Rest28Triple.Get (root.at w)) : Transfer (root.at w) := by
  exact bridge w (payl w get) (payr w get)
end CrossInverse1175Holdout81
