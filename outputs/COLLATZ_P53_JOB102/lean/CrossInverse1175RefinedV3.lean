import CrossInverse1175Gap201
namespace CrossInverse1175RefinedV3
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1500000
def root (r m : Nat) : Prog := ⟨49448809036951+641959232274432*r,641959232274432*m⟩
def hi (r m : Nat) : Prog := ⟨15859373557544+205891132094649*r,205891132094649*m⟩
def lo (r m : Nat) : Prog := ⟨587384205835+7625597484987*r,7625597484987*m⟩
def LeafOK (r m : Nat) (p : Prog) : Prop :=
  checkLeaf p ∧ separate p ∧ JointGate92V7Last22Guard.AvoidGate p.a p.d ∧ AutoRank.high weights522 p.a p.d=1 ∧
  p.d%2048=0 ∧ p.a%2048≠167 ∧ p.a%2048≠1021 ∧ p.a%2048≠1107 ∧
  4096*(2*p.a+1)<729*(2*(root r m).a+1) ∧ 4096*p.d≤729*(root r m).d
instance (r m : Nat) (p : Prog) : Decidable (LeafOK r m p) := by unfold LeafOK; infer_instance
theorem payLeaf (r m w : Nat) (p : Prog) (ok : LeafOK r m p) (get : Rest28Triple.Get ((root r m).at w)) : Transfer (p.at w) := by
  obtain ⟨C,S,G,W,D,R167,R1021,R1107,A,B⟩ := ok
  have P := AutoRank.upper weights522 p.a p.d w
  rw [W] at P
  have L := Nat.mul_le_mul_right (2*p.at w+1) P
  have K : newRank (p.at w)≤2*p.at w+1 := by simpa only [newRank,AutoRank.rank,Nat.one_mul] using L
  have H0 := Nat.mul_le_mul_right (2*(root r m).at w+1)
    (AutoRank.baseBound (fun g => decide (((root r m).at w)%g.m=g.r)) weights522)
  have H : 2*(root r m).at w+1≤newRank ((root r m).at w) := by simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H0
  have B' := Nat.mul_le_mul_right w B
  have price : NewDown ((root r m).at w) (p.at w) := by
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
  period : Nat
  l : Prog
  r : Prog
  lc : Nat
  rc : Nat
  lm : Nat
  rm : Nat
def Good (x : Row) : Prop :=
  LeafOK x.phase x.period x.l ∧ LeafOK x.phase x.period x.r ∧
  meet (hi x.phase x.period) 16 (xp x.l) x.lc=true ∧
  meet (yp x.l) x.lm (xp x.r) x.rm=true ∧
  meet (yp x.r) x.rc (lo x.phase x.period) 16=true
instance (r : Row) : Decidable (Good r) := by unfold Good; infer_instance
theorem pay (x : Row) (G : Good x) (w : Nat) (get : Rest28Triple.Get ((root x.phase x.period).at w)) : Transfer ((root x.phase x.period).at w) := by
  obtain ⟨L,R,HL,HK,HQ⟩ := G
  have p := payLeaf _ _ w x.l L get
  have q := payLeaf _ _ w x.r R get
  have H := shift_meet (hi x.phase x.period) 16 (xp x.l) x.lc HL w
  have K := shift_meet (yp x.l) x.lm (xp x.r) x.rm HK w
  have Q := shift_meet (yp x.r) x.rc (lo x.phase x.period) 16 HQ w
  rw [xp_at] at H
  rw [yp_at,xp_at] at K
  rw [yp_at] at Q
  have E : (root x.phase x.period).at w=Shadow1175Cut19BarrierV2.root.at (x.phase+x.period*w) := by
    dsimp [root,Prog.at,Shadow1175Cut19BarrierV2.root]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [E]
  apply Shadow1175Cut19BarrierV2.firstLink
  have A := shift_meet (xp Shadow1175Cut19BarrierV2.j) 20 Shadow1175Terminal1607V3.high 0 (by decide +kernel) (x.phase+x.period*w)
  have B := shift_meet Shadow1175Terminal1607V3.low 0 (yp Shadow1175Cut19BarrierV2.j) 20 (by decide +kernel) (x.phase+x.period*w)
  rw [xp_at] at A
  rw [yp_at] at B
  intro h
  have HH : Shadow1175Terminal1607V3.high.at (x.phase+x.period*w)=(hi x.phase x.period).at w := by
    dsimp [Shadow1175Terminal1607V3.high,Prog.at,hi]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have LL : Shadow1175Terminal1607V3.low.at (x.phase+x.period*w)=(lo x.phase x.period).at w := by
    dsimp [Shadow1175Terminal1607V3.low,Prog.at,lo]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [HH] at A
  rw [LL] at B
  exact B (Q (q (K (p (H (A h))))))


def rows201 : List Row := [⟨3932361,4194304,⟨28463845568703032595,30359882774148562944⟩,⟨101204784244277449237,107946249863639334912⟩,8,13,14,19⟩,
⟨2883785,8388608,⟨20873874875165891859,60719765548297125888⟩,⟨74218221778367615509,215892499727278669824⟩,8,13,15,20⟩,
⟨4522185,8388608,⟨32733204083817674259,60719765548297125888⟩,⟨116384725631351730709,215892499727278669824⟩,8,13,15,20⟩,
⟨2425033,16777216,⟨17553262696743392787,121439531096594251776⟩,⟨62411600699532063253,431784999454557339648⟩,8,13,16,21⟩,
⟨4128969,16777216,⟨29886965073741246483,121439531096594251776⟩,⟨106264764706635543061,431784999454557339648⟩,8,13,16,21⟩,
⟨4980937,16777216,⟨36053816262240173331,121439531096594251776⟩,⟨128191346710187282965,431784999454557339648⟩,8,13,16,21⟩,
⟨8650953,16777216,⟨62618713689620165907,121439531096594251776⟩,⟨222644315340871701013,431784999454557339648⟩,8,13,16,21⟩]
theorem rows201Good : rows201.all (fun r => decide (Good r)) = true := by decide +kernel
theorem every201 (r : Row) (mem : r ∈ rows201) (w : Nat) (get : Rest28Triple.Get ((root r.phase r.period).at w)) : Transfer ((root r.phase r.period).at w) :=
  pay r (of_decide_eq_true (List.all_eq_true.mp rows201Good r mem)) w get
end CrossInverse1175RefinedV3
