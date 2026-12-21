import Ports45
import Host61Compose
namespace HostPorts61Joint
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

private theorem local167 (u : Nat) (use : LiveNow (Ports45.F167 u) → Transfer (Ports45.F167 u)) : Transfer (Ports45.F167 u) := by
  let b := 1082131523751
  let e := 11888133931008
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*u)
  apply give _ (affineFlex b e u hf)
    (fun m r mem => P53Three.affineAvoid (t:=u) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain u (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*u)%2048=167 := by unfold b e; omega
  have pn : ¬ NewlyRemoved (b+e*u) := by
    rintro (p|p|p)
    · omega
    · have := Phase1107GuardedCandidate.cut_phase _ p; omega
    · exact not85 (by omega) p
  have pn56 : ¬ Phase1107AdaptiveNet.Cut (b+e*u) := by
    intro p
    have := Phase1107AfterTriple.on1107 p
    omega
  have live : LiveNow (b+e*u) := by
    refine ⟨⟨⟨hl,ha,h51,h1569,h829⟩,pn,pn56⟩,?_⟩
    rintro ⟨v,_,_,eq⟩
    unfold NineCRT.origin NineCRT.idx at eq
    omega
  exact use live

private theorem local1021 (u : Nat) (use : LiveNow (Ports45.F1021 u) → Transfer (Ports45.F1021 u)) : Transfer (Ports45.F1021 u) := by
  let b := 1351138765821
  let e := 14843406974976
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*u)
  apply give _ (affineFlex b e u hf)
    (fun m r mem => P53Three.affineAvoid (t:=u) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain u (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*u)%2048=1021 := by unfold b e; omega
  have pn : ¬ NewlyRemoved (b+e*u) := by
    rintro (p|p|p)
    · omega
    · have := Phase1107GuardedCandidate.cut_phase _ p; omega
    · exact not85 (by omega) p
  have pn56 : ¬ Phase1107AdaptiveNet.Cut (b+e*u) := by
    intro p
    have := Phase1107AfterTriple.on1107 p
    omega
  have live : LiveNow (b+e*u) := by
    refine ⟨⟨⟨hl,ha,h51,h1569,h829⟩,pn,pn56⟩,?_⟩
    rintro ⟨v,_,_,eq⟩
    unfold NineCRT.origin NineCRT.idx at eq
    omega
  exact use live

def Cut (i : Nat) : Prop := Ports45.Removed i ∨ ∃ u, i=HostMulti.J61 u

theorem external167 (ext : Rest Cut) (u : Nat) : Transfer (Ports45.F167 u) := by
  apply local167 u
  intro live
  apply ext _ live
  rintro (p|⟨v,h⟩)
  · exact Ports45.source167_separate u p
  · have eq := congrArg (fun x : Nat => x%2048) h
    change Ports45.F167 u % 2048 = HostMulti.J61 v % 2048 at eq
    unfold Ports45.F167 HostMulti.J61 at eq
    omega

theorem external1021 (ext : Rest Cut) (u : Nat) : Transfer (Ports45.F1021 u) := by
  apply local1021 u
  intro live
  apply ext _ live
  rintro (p|⟨v,h⟩)
  · exact Ports45.source1021_separate u p
  · have eq := congrArg (fun x : Nat => x%2048) h
    change Ports45.F1021 u % 2048 = HostMulti.J61 v % 2048 at eq
    unfold Ports45.F1021 HostMulti.J61 at eq
    omega

theorem source_cases (k : Ports45.Port × Nat) :
    Ports45.src k = Ports45.F167 k.2 ∨ Ports45.src k = Ports45.F1021 k.2 := by
  rcases k with ⟨p,u⟩
  cases p <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem new61 (ext : Rest Cut) (u : Nat) : Transfer (HostMulti.J61 u) :=
  Host61TwoPorts.from_two u (external167 ext u) (external1021 ext u)

theorem newPort (ext : Rest Cut) (k : Ports45.Port × Nat) : Transfer (Ports45.dst k) := by
  apply Ports45.bridge k
  rcases source_cases k with h|h
  · rw [h]
    exact external167 ext k.2
  · rw [h]
    exact external1021 ext k.2

theorem remaining_iff : Rest HostMulti.Removed ↔ Rest Cut := by
  refine ⟨?_,?_⟩
  · intro rem i live no
    apply rem i live
    exact fun h => no (.inl (.inl h))
  · intro ext i live old
    by_cases h : Cut i
    · rcases h with (base|⟨k,eq⟩)|⟨u,eq⟩
      · exact False.elim (old base)
      · rw [eq]
        exact newPort ext k
      · rw [eq]
        exact new61 ext u
    · exact ext i live h

theorem remaining_iff_from61 : Rest Host61Compose.Cut ↔ Rest Cut :=
  Host61Compose.remaining_iff.symm.trans remaining_iff

#print axioms remaining_iff_from61
#print axioms source_cases
#print axioms remaining_iff
end HostPorts61Joint
