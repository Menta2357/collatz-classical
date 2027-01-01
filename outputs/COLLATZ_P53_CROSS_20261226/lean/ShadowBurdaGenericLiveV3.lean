import ShadowBurdaGenericGroup
import ShadowDyadicAdmissionExactV2
import PortNightLive
import CompressionDelta
namespace ShadowBurdaGenericLiveV3
open Net15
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

private theorem before {j : Nat} (hf : FlexSafe j)
    (n : ∀ m r, (m,r) ∈ masks → j%m≠r)
    (retain : ¬R107Adaptive.Added135 j)
    (ng : ¬Fusion701Pruned.NeighborGuard j) (direct : ¬Base0Direct27.Direct j)
    (fav : ¬CollatzResidualBase0Rank0A11Favorable.Removed j) : WasPending j := by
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
  refine ⟨live, retain,
    (n 2048 51 (by decide)), (n 2048 1569 (by decide)), ?_⟩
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


def mods : List (Nat×Nat) := [(2,0),(8192,8191),(32,15),(2048,1585),(196608,45),(128,103),(256,205),(512,343),(2048,443),(2048,797),(2048,1387),(2048,1431),(2048,1563),(2048,1917),(2048,683),(2048,1365),(1179648,771),(32,19),(32,20),(128,35),(128,64),(256,159),(256,251),(512,16),(512,87),(512,93),(512,167),(512,205),(512,256),(512,332),(512,483),(1024,31),(1024,61),(1024,96),(1024,259),(1024,260),(1024,290),(1024,488),(1024,503),(1024,731),(1024,752),(1024,891),(1024,967),(2048,855),(2048,973),(2048,1087),(2048,1251),(2048,1959),(2048,2015),(128,93),(2048,73),(2048,1107),(2048,85)]
def Guard (b : Nat) : Prop :=
  b<2048 ∧
  (∀ m r : Nat, (m,r)∈mods → b%Nat.gcd 2048 m≠r%Nat.gcd 2048 m) ∧
  (∀ m r : Nat, (m,r)∈masks → b%Nat.gcd 2048 m≠r%Nat.gcd 2048 m) ∧
  b%Nat.gcd 2048 R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd 2048 R107Adaptive.row.d

theorem avoid {b t m r : Nat} (h : Guard b) (mem : (m,r)∈mods) : (b+2048*t)%m≠r :=
  P53Three.affineAvoid (t:=t) (h.2.1 m r mem)

theorem live (b t : Nat) (hb : Guard b) (h3 : (b+2048*t)%3≠2) (h54 : (b+2048*t)%54≠9) :
    LiveNow (b+2048*t) := by
  have hn : ∀ m r, (m,r)∈masks → (b+2048*t)%m≠r := fun m r mem =>
    P53Three.affineAvoid (t:=t) (hb.2.2.1 m r mem)
  have hr' := retain (b:=b) (d:=2048) t hb.2.2.2
  have odd := avoid (t:=t) hb (m:=2) (r:=0) (by decide)
  have ha : FlexSafe (b+2048*t) := by
    refine ⟨by omega,odd,h3,?_,?_,?_,?_,?_,h54,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals exact avoid hb (by decide)
  have avo : ∀ m r, (m,r)∈mods → (b+2048*t)%m≠r := fun m r h => avoid hb h
  generalize eq : b+2048*t=i at *
  have old := before ha hn hr' (by
    rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · have h := avo 128 93 (by decide)
      rw [Nat.mul_assoc] at hc
      omega) (by
    rintro ⟨s,rev,k,c,pre,entry,odd',ph⟩
    cases pre
    · have H := avo 32 19 (by decide)
      omega
    · have H := avo 32 20 (by decide)
      omega
    · have H := avo 128 35 (by decide)
      omega
    · have H := avo 128 64 (by decide)
      omega
    · have H := avo 128 103 (by decide)
      omega
    · have H := avo 256 159 (by decide)
      omega
    · have H := avo 256 251 (by decide)
      omega
    · have H := avo 512 16 (by decide)
      omega
    · have H := avo 512 87 (by decide)
      omega
    · have H := avo 512 93 (by decide)
      omega
    · have H := avo 512 167 (by decide)
      omega
    · have H := avo 512 205 (by decide)
      omega
    · have H := avo 512 256 (by decide)
      omega
    · have H := avo 512 332 (by decide)
      omega
    · have H := avo 512 483 (by decide)
      omega
    · have H := avo 1024 31 (by decide)
      omega
    · have H := avo 1024 61 (by decide)
      omega
    · have H := avo 1024 96 (by decide)
      omega
    · have H := avo 1024 259 (by decide)
      omega
    · have H := avo 1024 260 (by decide)
      omega
    · have H := avo 1024 290 (by decide)
      omega
    · have H := avo 1024 488 (by decide)
      omega
    · have H := avo 1024 503 (by decide)
      omega
    · have H := avo 1024 731 (by decide)
      omega
    · have H := avo 1024 752 (by decide)
      omega
    · have H := avo 1024 891 (by decide)
      omega
    · have H := avo 1024 967 (by decide)
      omega
    ) (by
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank
    · have H := avo 2048 443 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 797 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 855 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 973 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1087 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1251 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1387 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1431 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1563 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1917 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1959 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 2015 (by decide)
      simp only [A11Favorable.a] at *
      omega
    )
  refine ⟨⟨old,?_,?_⟩,?_⟩
  · rintro (p|p|p)
    · exact avo 2048 73 (by decide) p
    · exact avo 2048 1107 (by decide) (Phase1107GuardedCandidate.cut_phase _ p)
    · exact not85 (avo 2048 85 (by decide)) p
  · intro p
    exact avo 2048 1107 (by decide) (Phase1107AfterTriple.on1107 p)
  · rintro ⟨v,_,_,he⟩
    have H := avo 2048 1107 (by decide)
    unfold NineCRT.origin NineCRT.idx at he
    omega
end ShadowBurdaGenericLiveV3
