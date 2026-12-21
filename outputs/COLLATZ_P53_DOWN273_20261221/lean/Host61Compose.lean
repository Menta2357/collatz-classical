import HostMulti
import Host61TwoPorts
namespace Host61Compose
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

private theorem phase_removed {i : Nat} (h : HostMulti.Removed i) : Host61TwoPorts.ReplacedPhase i := by
  rcases h with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · obtain ⟨v,rfl⟩ := h0
    have h : Frontier2047HostPartition.H v % 2048 = 1107 := by unfold Frontier2047HostPartition.H; omega
    unfold Host61TwoPorts.ReplacedPhase
    rw [h]
    decide
  · obtain ⟨v,rfl⟩ := h1
    have h : HostMulti.J295 v % 2048 = 295 := by unfold HostMulti.J295; omega
    unfold Host61TwoPorts.ReplacedPhase
    rw [h]
    decide
  · obtain ⟨v,rfl⟩ := h2
    have h : HostMulti.J109 v % 2048 = 109 := by unfold HostMulti.J109; omega
    unfold Host61TwoPorts.ReplacedPhase
    rw [h]
    decide
  · obtain ⟨v,rfl⟩ := h3
    have h : HostMulti.J627 v % 2048 = 627 := by unfold HostMulti.J627; omega
    unfold Host61TwoPorts.ReplacedPhase
    rw [h]
    decide
  · obtain ⟨v,rfl⟩ := h4
    have h : HostMulti.J567 v % 2048 = 567 := by unfold HostMulti.J567; omega
    unfold Host61TwoPorts.ReplacedPhase
    rw [h]
    decide
  · obtain ⟨v,rfl⟩ := h5
    have h : HostMulti.J141 v % 2048 = 141 := by unfold HostMulti.J141; omega
    unfold Host61TwoPorts.ReplacedPhase
    rw [h]
    decide
  · obtain ⟨v,rfl⟩ := h6
    have h : HostMulti.J619 v % 2048 = 619 := by unfold HostMulti.J619; omega
    unfold Host61TwoPorts.ReplacedPhase
    rw [h]
    decide
  · obtain ⟨v,rfl⟩ := h7
    have h : HostMulti.J345 v % 2048 = 345 := by unfold HostMulti.J345; omega
    unfold Host61TwoPorts.ReplacedPhase
    rw [h]
    decide
  · obtain ⟨v,rfl⟩ := h8
    have h : HostMulti.J415 v % 2048 = 415 := by unfold HostMulti.J415; omega
    unfold Host61TwoPorts.ReplacedPhase
    rw [h]
    decide
  · obtain ⟨v,rfl⟩ := h9
    have h : Host24.J v % 2048 = 2009 := by unfold Host24.J; omega
    unfold Host61TwoPorts.ReplacedPhase
    rw [h]
    decide

def Cut (i : Nat) : Prop := HostMulti.Removed i ∨ ∃ u, i = HostMulti.J61 u

private theorem not_cut {i : Nat} (h : ¬Host61TwoPorts.ReplacedPhase i) : ¬Cut i := by
  rintro (removed|⟨u,rfl⟩)
  · exact h (phase_removed removed)
  · apply h
    have eq : HostMulti.J61 u%2048=61 := by unfold HostMulti.J61; omega
    unfold Host61TwoPorts.ReplacedPhase
    rw [eq]
    decide

private theorem leaf (ext : Rest Cut) (b e t : Nat)
    (hf : AffineFlex b e)
    (hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true)
    (hr : b%Nat.gcd e R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd e R107Adaptive.row.d)
    (h73 : (b+e*t)%2048≠73) (h85 : (b+e*t)%2048≠85)
    (h11 : (b+e*t)%2048≠1107)
    (hp : ¬Host61TwoPorts.ReplacedPhase (b+e*t)) : Transfer (b+e*t) := by
  apply give _ (affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t hr)
  intro hl ha h51 h1569 h829
  have pn : ¬ NewlyRemoved (b+e*t) := fun h =>
    h.elim h73 (fun v => v.elim (fun p => h11 (Phase1107GuardedCandidate.cut_phase _ p)) (not85 h85))
  have pn56 : ¬ Phase1107AdaptiveNet.Cut (b+e*t) := fun p => h11 (Phase1107AfterTriple.on1107 p)
  apply ext _ ⟨⟨⟨hl,ha,h51,h1569,h829⟩,pn,pn56⟩,?_⟩ (not_cut hp)
  rintro ⟨v,_,_,eq⟩
  apply h11
  unfold NineCRT.origin NineCRT.idx at eq
  omega

theorem transfer61 (ext : Rest Cut) (t : Nat) : Transfer (HostMulti.J61 t) := by
  have pb := leaf ext 1082131523751 11888133931008 t
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Host61TwoPorts.no_return_B t)
  have pc := leaf ext 1351138765821 14843406974976 t
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Host61TwoPorts.no_return_C t)
  exact Host61TwoPorts.from_two t pb pc

theorem remaining_iff : Rest HostMulti.Removed ↔ Rest Cut := by
  refine ⟨fun rem i hl hn => rem i hl (fun p => hn (.inl p)), ?_⟩
  intro ext i hl noOld
  by_cases h : ∃ t, i=HostMulti.J61 t
  · rcases h with ⟨t,rfl⟩
    exact transfer61 ext t
  · exact ext i hl (fun q => q.elim noOld h)

#print axioms transfer61
#print axioms remaining_iff
end Host61Compose
