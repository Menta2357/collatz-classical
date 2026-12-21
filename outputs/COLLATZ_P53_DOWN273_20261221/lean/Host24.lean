import FrontierOuterFull
import Frontier2047HostPartition
namespace Host24
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
private theorem give {j : Nat} (ih : Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 → ¬Phase829.Removed j → Transfer j) (hf : FlexSafe j)
    (n : ∀ m r, (m,r) ∈ masks → j%m≠r) (retain : ¬R107Adaptive.Added135 j) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have hu : P53Three.U j := uOfFlex hf ng direct fav
  have live : P53Balance.Live j := by
    refine ⟨(P53Local521.liveSpec j).mpr ⟨hu.1,?_⟩,?_⟩
    · rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
      · exact PhaseSeven.avoidsParent hu (n 32 3 (by decide)) (n 2048 341 (by decide)) (n 2048 1075 (by decide)) old
      · exact n 2048 7 (by decide) seven
      · exact n 256 199 (by decide) e199
      · exact n 2048 13 (by decide) h13
      · exact n 2048 21 (by decide) h21
      · exact n 2048 25 (by decide) h25
      · rcases prev with h|h|h
        · exact n 2048 1 (by decide) h
        · exact n 2048 27 (by decide) h
        · exact n 2048 31 (by decide) h
      · rcases mid with h|h
        · exact n 2048 33 (by decide) h
        · exact n 2048 37 (by decide) h
      · rcases last with h|h
        · exact n 2048 39 (by decide) h
        · exact n 2048 677 (by decide) h
      · exact n 2048 29 (by decide) ph29
      · rcases both with h|h
        · exact n 2048 217 (by decide) h
        · exact n 2048 1557 (by decide) h
      · exact n 2048 43 (by decide) ph43
      · exact n 2048 49 (by decide) ph49
    · rintro (h|h|h)
      · exact n 2048 55 (by decide) h
      · exact n 2048 57 (by decide) h
      · exact n 2048 69 (by decide) h
  refine ih live retain
    (n 2048 51 (by decide)) (n 2048 1569 (by decide)) ?_
  rintro ((h|h|h|h)|h)
  · exact n 2048 2041 (by decide) h
  · exact n 2048 555 (by decide) h
  · exact n 2048 1239 (by decide) h
  · exact n 2048 405 (by decide) h
  · exact n 2048 829 (by decide) h




private theorem retain {b d : Nat} (t : Nat)
    (h : b%Nat.gcd d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd d R107Adaptive.row.d) :
    ¬ R107Adaptive.Added135 (b+d*t) := by
  rintro ⟨z,eq⟩
  apply P53Three.affineAvoid (t:=t) h
  rw [eq,(R107Adaptive.rowSpec z).1,Nat.add_mod,Nat.mul_mod]
  rw [Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by decide)

private theorem not85 {i : Nat} (h : i%2048≠85) : ¬Joint73_1107_85.Cut85 i := by
  rintro ⟨r, hr, u, rfl⟩
  have all : Joint73_1107_85.rows.all (fun r =>
      decide (r.a%2048=85 ∧ r.d%2048=0)) = true := by decide +kernel
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp all r hr)
  apply h
  rw [Nat.add_mod,Nat.mul_mod,ha,hd]
  simp

def Cut (i : Nat) := FrontierOuterFull.Cut i ∨ ∃ u, i=H u ∧ (¬Gap u ∨ u%27=24)
def J (t : Nat) := 3390510517714905+3799912185593856*t
theorem externalJ (ext : Rest Cut) (t : Nat) : Transfer (J t) := by
  let b := 3390510517714905
  let e := 3799912185593856
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*t)
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t (by decide +kernel))
  intro hl ha h51 h1569 h829
  have h : (b+e*t)%2048=2009 := by unfold b e; omega
  have pn : ¬ NewlyRemoved (b+e*t) := by
    rintro (p|p|p)
    · omega
    · have := Phase1107GuardedCandidate.cut_phase _ p; omega
    · exact not85 (by omega) p
  have pn56 : ¬ Phase1107AdaptiveNet.Cut (b+e*t) := by
    intro p
    have := Phase1107AfterTriple.on1107 p
    omega
  apply ext _ ⟨⟨⟨hl,ha,h51,h1569,h829⟩,pn,pn56⟩,?_⟩
  · rintro (⟨u,eq⟩|⟨u,eq,_⟩)
    · unfold NineCRT.origin NineCRT.idx at eq; omega
    · unfold H at eq; omega
  · rintro ⟨u,_,_,eq⟩
    unfold NineCRT.origin NineCRT.idx at eq; omega

theorem transfer (ext : Rest Cut) (t : Nat) : Transfer (H (24+27*t)) := by
  have p := externalJ ext t
  unfold J at p
  have x := shift_meet (xp ⟨143198672933971,160489808068608⟩) 0 (xp ⟨3390510517714905,3799912185593856⟩) 22 (by decide +kernel) t
  have y := shift_meet (yp ⟨3390510517714905,3799912185593856⟩) 32 (yp ⟨143198672933971,160489808068608⟩) 10 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H (24+27*t)=143198672933971+160489808068608*t by unfold H; omega]
  exact fun hx => y (p (x hx))

theorem remaining_iff : Rest FrontierOuterFull.Cut ↔ Rest Cut := by
  refine ⟨fun rem i hl hn => rem i hl (fun p => hn (.inl p)), ?_⟩
  intro ext
  have aux : ∀ n : Nat, ∀ i, P53Balance.newRank i=n → LiveNow i → Transfer i := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n rec i hr live
    have ih : Below i := by
      intro j hj down
      unfold P53Balance.NewDown at down
      exact rec _ (by omega) j rfl hj
    by_cases hit : Cut i
    · rcases hit with ⟨v,rfl⟩ | ⟨u,rfl,g⟩
      · exact FrontierOuterFull.all v ih
      rcases g with g|g
      · exact Frontier2047HostUnion.pay _ ((cut_iff u).mpr g) ih
      · rw [show u=24+27*(u/27) by omega]
        exact transfer ext _
    exact ext i live hit
  exact fun i hl _ => aux _ i rfl hl
#print axioms transfer
#print axioms remaining_iff
end Host24
