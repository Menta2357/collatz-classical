import Host24
namespace HostAll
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

/-- The complete host family, including the three classes left after Host24. -/
def Cut (i : Nat) : Prop := ∃ u, i=H u

def J (u : Nat) := 115297174683757+1266637395197952*u

theorem origin_as_H (v : Nat) : NineCRT.origin v = H (14880+36864*v) := by
  unfold NineCRT.origin NineCRT.idx H
  omega

theorem externalJ (ext : Rest Cut) (u : Nat) : Transfer (J u) := by
  let b := 115297174683757
  let e := 1266637395197952
  have hf : AffineFlex b e := by decide +kernel
  have hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) = true := by decide +kernel
  change Transfer (b+e*u)
  apply give _ (affineFlex b e u hf)
    (fun m r mem => P53Three.affineAvoid (t:=u) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain u (by decide +kernel))
  intro hl ha h51 h1569 h829
  have phase : (b+e*u)%2048=109 := by unfold b e; omega
  have pn : ¬ NewlyRemoved (b+e*u) := by
    rintro (p|p|p)
    · omega
    · have := Phase1107GuardedCandidate.cut_phase _ p; omega
    · exact not85 (by omega) p
  have pn56 : ¬ Phase1107AdaptiveNet.Cut (b+e*u) := by
    intro p
    have := Phase1107AfterTriple.on1107 p
    omega
  apply ext _ ⟨⟨⟨hl,ha,h51,h1569,h829⟩,pn,pn56⟩,?_⟩
  · rintro ⟨v,eq⟩
    unfold H at eq
    omega
  · rintro ⟨v,_,_,eq⟩
    unfold NineCRT.origin NineCRT.idx at eq
    omega

theorem transfer (ext : Rest Cut) (u : Nat) : Transfer (H u) := by
  have p := externalJ ext u
  unfold J at p
  have x := shift_meet (xp ⟨541065761875,5944066965504⟩) 12
    (xp ⟨115297174683757,1266637395197952⟩) 34 (by decide +kernel) u
  have y := shift_meet (yp ⟨115297174683757,1266637395197952⟩) 30
    (yp ⟨541065761875,5944066965504⟩) 8 (by decide +kernel) u
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  rw [show H u=541065761875+5944066965504*u by rfl]
  exact fun hx => y (p (x hx))

theorem oldCut_subset (i : Nat) (h : Host24.Cut i) : Cut i := by
  change FrontierOuterFull.Cut i ∨ (∃ u, i=H u ∧ (¬Gap u ∨ u%27=24)) at h
  rcases h with old | ⟨u,eq,_⟩
  · rcases old with ⟨v,eq⟩
    exact ⟨14880+36864*v, eq.trans (origin_as_H v)⟩
  · exact ⟨u,eq⟩

theorem remaining_iff : Rest Host24.Cut ↔ Rest Cut := by
  refine ⟨?_,?_⟩
  · intro old i live hnot
    exact old i live (fun h => hnot (oldCut_subset i h))
  · intro ext i live _
    by_cases h : Cut i
    · rcases h with ⟨u,rfl⟩
      exact transfer ext u
    · exact ext i live h

theorem remaining_iff_exact : Rest Host24.Cut ↔ Rest (fun i => ∃ u, i=H u) :=
  remaining_iff

#print axioms transfer
#print axioms remaining_iff_exact
end HostAll
