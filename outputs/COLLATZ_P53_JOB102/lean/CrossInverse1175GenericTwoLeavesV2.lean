import CrossInverse1175FiveAdicBank
namespace CrossInverse1175GenericTwoLeavesV2
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000
def root (r : Nat) : Prog := ⟨49448809036951+641959232274432*r,641959232274432*65536⟩
def hi (r : Nat) : Prog := ⟨15859373557544+205891132094649*r,205891132094649*65536⟩
def lo (r : Nat) : Prog := ⟨587384205835+7625597484987*r,7625597484987*65536⟩
def LeafOK (r : Nat) (p : Prog) : Prop :=
  checkLeaf p ∧ separate p ∧ JointGate92V7Last22Guard.AvoidGate p.a p.d ∧ AutoRank.high weights522 p.a p.d=1 ∧
  p.d%2048=0 ∧ p.a%2048≠167 ∧ p.a%2048≠1021 ∧ p.a%2048≠1107 ∧
  4096*(2*p.a+1)<729*(2*(root r).a+1) ∧ 4096*p.d≤729*(root r).d
instance (r : Nat) (p : Prog) : Decidable (LeafOK r p) := by unfold LeafOK; infer_instance
theorem payLeaf (r w : Nat) (p : Prog) (ok : LeafOK r p) (get : Rest28Triple.Get ((root r).at w)) : Transfer (p.at w) := by
  obtain ⟨C,S,G,W,D,R167,R1021,R1107,A,B⟩ := ok
  have P := AutoRank.upper weights522 p.a p.d w
  rw [W] at P
  have L := Nat.mul_le_mul_right (2*p.at w+1) P
  have K : newRank (p.at w)≤2*p.at w+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*(root r).at w+1)
    (AutoRank.baseBound (fun g => decide (((root r).at w)%g.m=g.r)) weights522)
  have H : 2*(root r).at w+1≤newRank ((root r).at w) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  have B' := Nat.mul_le_mul_right w B
  have price : NewDown ((root r).at w) (p.at w) := by
    unfold NewDown
    simp only [Prog.at,Nat.mul_add,Nat.mul_assoc] at A B' K H ⊢
    omega
  have residue : p.at w%2048=p.a%2048 := by
    unfold Prog.at
    rw [Nat.add_mod,Nat.mul_mod,D]
    simp
  apply payExact C S price (by rw [residue]; exact ⟨R167,R1021⟩) G get
  · rintro ⟨v,e,_⟩
    have H : p.at w%2048=1107 := by
      unfold Phase1107GuardedCandidate.a at e
      omega
    exact R1107 (residue.symm.trans H)
  · rintro ⟨z,rm,v,e,_⟩
    have H := of_decide_eq_true (List.all_eq_true.mp adaptiveRows z rm)
    have he : Phase1107AdaptiveNet.val z v%49152=1107 := by
      unfold Phase1107AdaptiveNet.val
      rw [Nat.add_mod,Nat.mul_mod,H.1,H.2]
      simp
    rw [←e] at he
    exact R1107 (by omega)
  · rintro ⟨v,_,_,e⟩
    have H : p.at w%2048=1107 := by
      unfold NineCRT.origin NineCRT.idx at e
      omega
    exact R1107 (residue.symm.trans H)
structure Row where
  phase : Nat
  l : Prog
  r : Prog
  lc : Nat
  rc : Nat
  lm : Nat
  rm : Nat
def Good (x : Row) : Prop :=
  LeafOK x.phase x.l ∧ LeafOK x.phase x.r ∧
  meet (hi x.phase) 16 (xp x.l) x.lc=true ∧
  meet (yp x.l) x.lm (xp x.r) x.rm=true ∧
  meet (yp x.r) x.rc (lo x.phase) 16=true
instance (r : Row) : Decidable (Good r) := by unfold Good; infer_instance
theorem pay (x : Row) (G : Good x) (w : Nat) (get : Rest28Triple.Get ((root x.phase).at w)) : Transfer ((root x.phase).at w) := by
  obtain ⟨L,R,HL,HK,HQ⟩ := G
  have p := payLeaf _ w x.l L get
  have q := payLeaf _ w x.r R get
  have H := shift_meet (hi x.phase) 16 (xp x.l) x.lc HL w
  have K := shift_meet (yp x.l) x.lm (xp x.r) x.rm HK w
  have Q := shift_meet (yp x.r) x.rc (lo x.phase) 16 HQ w
  rw [xp_at] at H
  rw [yp_at,xp_at] at K
  rw [yp_at] at Q
  have E : (root x.phase).at w=Shadow1175Cut19BarrierV2.root.at (x.phase+65536*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    omega
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (x.phase+65536*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (x.phase+65536*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have HH : Shadow1175Terminal1607V3.high.at (x.phase+65536*w)=(hi x.phase).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at,hi]; omega
  have LL : Shadow1175Terminal1607V3.low.at (x.phase+65536*w)=(lo x.phase).at w := by
    dsimp [Shadow1175Terminal1607V3.low,Prog.at,lo]; omega
  rw [HH] at A
  rw [LL] at B
  exact B (Q (q (K (p (H (A h))))))
end CrossInverse1175GenericTwoLeavesV2
