import Adaptive51
import Stress51R11Total

namespace Sector51
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Dual51 Adaptive51
open P53Balance (Live NewDown)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

/-- All 51 inputs satisfying the two ternary guards are live in the parent. -/
theorem live51 {i : Nat} (hi : i%2048=51) (ht : i%3≠2) (hs : i%54≠9) :
    Live i ∧ ¬R107Adaptive.Added135 i := by
  refine ⟨Wide51.actual (Or.inl hi) ?_,fun h => ?_⟩
  · unfold P53Three.Safe
    repeat' first | constructor | omega
  · have hh := addedPhase h; omega

/-- The two other affine bridges now have their leaf checked at the new parent. -/
theorem even3 (u : Nat) (ih : IH (Nexo51Even3.a u)) : Transfer (Nexo51Even3.a u) := by
  apply (Nexo51Even3.oriented u).mpr
  apply ih
  refine ⟨Wide51.actual (by unfold Nexo51Even3.c; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel)),
    fun h => ?_,by unfold Nexo51Even3.c; omega,Nexo51Even3.priced u⟩
  have hp := addedPhase h
  unfold Nexo51Even3.c at hp; omega

theorem even5 (u : Nat) (ih : IH (Nexo51Even5Refined.a u)) :
    Transfer (Nexo51Even5Refined.a u) := by
  apply (Nexo51Even5Refined.oriented u).mpr
  apply ih
  refine ⟨Wide51.actual (by unfold Nexo51Even5Refined.c; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel)),
    fun h => ?_,by unfold Nexo51Even5Refined.c; omega,Nexo51Even5Refined.priced u⟩
  have hp := addedPhase h
  unfold Nexo51Even5Refined.c at hp; omega

namespace Eleven
open Nexo51R11Total
private theorem liveFromU {i : Nat} (res : i%2048=51 ∨ i%1024=887 ∨ i%2048=1063 ∨ i%2048=1351 ∨ i%2048=1501) (hu : P53Three.U i) : Live i := by
  refine ⟨(P53Local521.liveSpec i).mpr ⟨hu.1,?_⟩,by unfold P53Local521.Target; omega⟩
  rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
  · exact PhaseSeven.avoidsParent hu (by omega) (by omega) (by omega) old
  · omega
  · unfold P53E199.Family at e199
    omega
  · omega
  · omega
  · omega
  · exact (by unfold P53Local322.Target; omega : ¬P53Local322.Target i) prev
  · exact (by unfold Holdout37.Target; omega : ¬Holdout37.Target i) mid
  · exact (by unfold CollatzResidualBase0Rank0P53Phase39_677.Added; omega :
      ¬CollatzResidualBase0Rank0P53Phase39_677.Added i) last
  · exact (by unfold P53Local29.Target; omega : ¬P53Local29.Target i) ph29
  · exact (by unfold P53Local376.Target; omega : ¬P53Local376.Target i) both
  · exact (by unfold P53Local43.Target; omega : ¬P53Local43.Target i) ph43
  · exact (by unfold P53Local49.Target; omega : ¬P53Local49.Target i) ph49


theorem pay (v : Nat) (ih : IH (a v)) : Transfer (a v) := by
  obtain ⟨e,u,hu,hk,hm|hm⟩ := guards v
  · intro hx
    have cx := (P53Three.meeting (aX v) (cX v)).mp hx
    have cy := ih _ ⟨livec v,keptc v,by unfold c; omega,pricec v⟩ cx
    have dx := (P53Three.meeting (cY v) (dX v)).mp cy
    exact (meetsPrimary v e u hu hk hm).mp
      (ih _ ⟨lived v,keptd v,by unfold d; omega,priced v⟩ dx)
  · intro hx
    have bx := (P53Three.meeting (aX v) (bX v)).mp hx
    have byv := ih _ ⟨liveb v,keptb v,by unfold b; omega,priceb v⟩ bx
    have fx := (P53Three.meeting (bY v) (fX v)).mp byv
    apply (meetsDual v e u hu hk hm).mp
    have hf : Transfer (f v) := by
      by_cases ng : Fusion701Pruned.NeighborGuard (f v)
      · exact P53Flex.neighborTransfer ng
      by_cases dir : Base0Direct27.Direct (f v)
      · exact Base0Direct27.transfer _ dir
      by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed (f v)
      · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
      have lf := liveFromU (i:=f v)
        (Or.inr (Or.inr (Or.inr (Or.inr (by unfold f; omega))))) (P53Flex.uOfFlex (flexf v) ng dir fav)
      exact ih _ ⟨lf, keptf v,by unfold f; omega,pricef v⟩
    exact hf fx
end Eleven

/-- An extensional union, so coincident guards are counted only once. -/
def Extra (i : Nat) : Prop :=
  Wide51.Wide i ∨ Nexo51R11Total.Added11 i ∨
  (∃ u, i=Nexo51Even3.a u) ∨ (∃ u, i=Nexo51Even5Refined.a u) ∨
  (∃ s, i=NexoStress51Canonical.a s ∧ Ready i (NexoStress51Canonical.b s)) ∨
  (∃ t, i=origin t ∧ Gate t)

theorem phase (i : Nat) (h : Extra i) : i%2048=51 := by
  rcases h with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨s,rfl,_⟩|⟨t,rfl,_⟩
  · unfold Wide51.a; omega
  · unfold Nexo51R11Total.a; omega
  · unfold Nexo51Even3.a; omega
  · unfold Nexo51Even5Refined.a; omega
  · unfold NexoStress51Canonical.a; omega
  · unfold origin; omega

theorem step (i : Nat) (h : Extra i) (ih : IH i) : Transfer i := by
  rcases h with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨s,rfl,hr⟩|⟨t,rfl,hg⟩
  · exact Wide51.pays u ih
  · exact Eleven.pay u ih
  · exact even3 u ih
  · exact even5 u ih
  · exact (NexoStress51Canonical.transfer s).mpr (readyPays hr ih)
  · exact Adaptive51.pays t hg ih

theorem allR15 (v : Nat) : Extra (Nexo51R15Total.a v) :=
  Or.inl ⟨24+27*v,Wide51.embeds v⟩
theorem allR11 (v : Nat) : Extra (Nexo51R11Total.a v) :=
  Or.inr (Or.inl ⟨v,rfl⟩)

theorem residual_iff : CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ Rest Extra :=
  combine Extra phase step

theorem convergence_iff : (∀ n : Nat, 0<n → Converges n) ↔ Rest Extra :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans residual_iff

/-- The adaptive method also has genuinely new coverage beyond the prefix 18483. -/
theorem outsidePrefix (v : Nat) :
    let i := origin (17+432*v)
    Live i ∧ ¬R107Adaptive.Added135 i ∧ ¬Nexo51EightCuts.Covered i ∧
    i%32768≠18483 ∧ Extra i := by
  dsimp only
  have hh := live51 (i:=origin (17+432*v)) (by unfold origin; omega)
    (by unfold origin; omega) (by unfold origin; omega)
  refine ⟨hh.1,hh.2,?_,by unfold origin; omega,?_⟩
  · intro h
    have hm := Nexo51EightCuts.coveredResidues h
    unfold origin at hm; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨17+432*v,rfl,
      by rw [show 17+432*v=1+16*(1+27*v) by omega]; exact firstFamily _⟩))))

/-- An infinite family is still left by this selector. This is a statement
    about the certificate domain, independent of actual convergence. -/
theorem stillOpen (v : Nat) :
    let i := origin (2+55296*v)
    Live i ∧ ¬R107Adaptive.Added135 i ∧ ¬Nexo51EightCuts.Covered i ∧ ¬Extra i := by
  dsimp only
  have hh := live51 (i:=origin (2+55296*v)) (by unfold origin; omega)
    (by unfold origin; omega) (by unfold origin; omega)
  refine ⟨hh.1,hh.2,?_,?_⟩
  · intro h
    have hm := Nexo51EightCuts.coveredResidues h
    unfold origin at hm; omega
  · rintro (⟨u,h⟩|⟨u,h⟩|⟨u,h⟩|⟨u,h⟩|⟨s,h,_⟩|⟨t,h,hg⟩)
    · unfold origin Wide51.a at h; omega
    · unfold origin Nexo51R11Total.a at h; omega
    · unfold origin Nexo51Even3.a at h; omega
    · unfold origin Nexo51Even5Refined.a at h; omega
    · unfold origin NexoStress51Canonical.a at h; omega
    · unfold origin at h
      obtain ⟨r,p,eq,rest⟩ := hg
      cases r with
      | zero =>
        simp only [Nat.pow_zero,Nat.one_mul] at eq rest
        rcases rest with ⟨_,hy⟩|⟨d,k,u,he,_⟩
        · unfold EvenOK at hy; omega
        · omega
      | succ r =>
        rw [Nat.pow_succ,show 4^r*4*p=4*(4^r*p) by ac_rfl] at eq
        omega
end Sector51
