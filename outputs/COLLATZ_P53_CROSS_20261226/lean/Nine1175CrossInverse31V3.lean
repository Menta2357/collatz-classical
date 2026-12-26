import Nine1175Q128Gap3
import AffineGapClockPhaseV2
namespace Nine1175CrossInverse31V3
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaRational13Historical1107 P53Balance
set_option maxHeartbeats 1000000
def leaf : Prog := ⟨75814103269570027059,202170937101722320896⟩
def hi : Prog := ⟨9*506569406531497952-1,9*1350851717672992089⟩
def lo : Prog := ⟨506569406531497952,1350851717672992089⟩
theorem links (k : Nat) :
    orbit (X (leaf.at k)) 31=9*Shadow1175InverseNineV2.q k-1 ∧
    orbit (Y (leaf.at k)) 31=Shadow1175InverseNineV2.q k := by
  have H := meet_sound (xp leaf) 31 hi 0 (by decide +kernel) k
  have L := meet_sound (yp leaf) 31 lo 0 (by decide +kernel) k
  rw [xp_at] at H
  rw [yp_at] at L
  change orbit (X (leaf.at k)) 31=4559124658783481567+12157665459056928801*k at H
  change orbit (Y (leaf.at k)) 31=506569406531497952+1350851717672992089*k at L
  refine ⟨?_,L⟩
  rw [H]
  unfold Shadow1175InverseNineV2.q
  omega
theorem bridge (k : Nat) (P : Transfer (leaf.at k)) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Shadow1175InverseNineV2.w k)) := by
  apply Shadow1175InverseNineV2.transferOfTerminal k
  intro H
  obtain ⟨A,B⟩ := links k
  have L := converges_shift (X (leaf.at k)) 31
  have R := converges_shift (Y (leaf.at k)) 31
  rw [A] at L
  rw [B] at R
  exact R.mpr (P (L.mp H))

def root : Prog := ⟨2019429181272993463447,5385144351531158470656⟩
theorem rootEq (k : Nat) : root.at k=Shadow1175DifferenceFourSelectorV2.index (Shadow1175InverseNineV2.w k) := by
  change 2019429181272993463447+5385144351531158470656*k=Shadow1175DifferenceFourSelectorV2.index (Shadow1175InverseNineV2.w k)
  unfold Shadow1175DifferenceFourSelectorV2.index Shadow1175InverseNineV2.w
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
end Nine1175CrossInverse31V3
