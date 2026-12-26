import Nine1175CrossInverse31V3
namespace DifferenceFourCrossInverse27V2
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1000000
def leaf : Prog := ⟨1856424156723,12635683568857645056⟩
def hi : Prog := ⟨198466014694,1350851717672992089⟩
def lo : Prog := ⟨198466014698,1350851717672992089⟩
theorem links (w : Nat) :
    orbit (X (leaf.at w)) 27=27*Shadow1175DifferenceFourSelectorV2.param w+22 ∧
    orbit (Y (leaf.at w)) 27=27*Shadow1175DifferenceFourSelectorV2.param w+26 := by
  have H := meet_sound (xp leaf) 27 hi 0 (by decide +kernel) w
  have L := meet_sound (yp leaf) 27 lo 0 (by decide +kernel) w
  rw [xp_at] at H
  rw [yp_at] at L
  dsimp [hi,lo,Prog.at] at H L
  change orbit (X (leaf.at w)) 27=198466014694+1350851717672992089*w at H
  change orbit (Y (leaf.at w)) 27=198466014698+1350851717672992089*w at L
  unfold Shadow1175DifferenceFourSelectorV2.param
  constructor <;> omega
theorem bridge (w : Nat) (P : Transfer (leaf.at w)) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index w) := by
  obtain ⟨A,B⟩ := links w
  obtain ⟨HL,HR⟩ := Shadow1175DifferenceFour.differenceFour (Shadow1175DifferenceFourSelectorV2.param w)
  have inf : Converges (3*(8*Shadow1175DifferenceFourSelectorV2.param w+7)-2) →
      Converges (8*Shadow1175DifferenceFourSelectorV2.param w+7) := by
    intro H
    have H' := (converges_shift _ 3).mpr H
    rw [HL,←A] at H'
    have G := P ((converges_shift _ 27).mp H')
    have G' := (converges_shift _ 27).mpr G
    rw [B] at G'
    apply (converges_shift _ 3).mp
    rwa [HR]
  have e : Shadow1175Inverse1607.z.at (8*w)=8*Shadow1175DifferenceFourSelectorV2.param w+7 := by
    dsimp [Shadow1175Inverse1607.z,Prog.at,Shadow1175DifferenceFourSelectorV2.param]
    omega
  rw [←e] at inf
  have I : Shadow1175Cut19BarrierV2.root.at (65536*(8*w))=Shadow1175DifferenceFourSelectorV2.index w := by
    dsimp [Shadow1175Cut19BarrierV2.root,Prog.at,Shadow1175DifferenceFourSelectorV2.index]
    omega
  rw [←I]
  exact Shadow1175DifferenceFourProgression.bridge _ inf
def root : Prog := ⟨49448809036951,336571521970697404416⟩
theorem rootEq (w : Nat) : root.at w=Shadow1175DifferenceFourSelectorV2.index w := by
  dsimp [root,Prog.at,Shadow1175DifferenceFourSelectorV2.index]
  omega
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
  rw [rootEq]
  exact bridge k P
end DifferenceFourCrossInverse27V2
