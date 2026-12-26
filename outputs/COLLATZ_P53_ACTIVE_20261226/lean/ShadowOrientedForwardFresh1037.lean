import ShadowOrientedGet15HistoricalWall
import PortNightLive
namespace ShadowOrientedForwardFresh1037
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


def a (t : Nat) := 2334134123533+2507653251072*t

theorem live (t : Nat) : LiveNow (a t) := by
  have ha := affineFlex 2334134123533 2507653251072 t (by decide +kernel)
  have hn : ∀ m r, (m,r) ∈ masks → (2334134123533+2507653251072*t)%m≠r := by
    intro m r mem
    have hm : masks.all (fun p => decide (2334134123533%Nat.gcd 2507653251072 p.1 ≠ p.2%Nat.gcd 2507653251072 p.1))=true := by decide +kernel
    exact P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem))
  have hr' := retain (b:=2334134123533) (d:=2507653251072) t (by decide +kernel)
  generalize eq : 2334134123533+2507653251072*t = i at *
  have h : i%2048=1037 := by omega
  have h3 : i%3=1 := by omega
  have old := before ha hn hr' (by
    rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega) (by
    rintro ⟨s,rev,k,c,pre,entry,odd,ph⟩
    cases pre <;> omega) (by
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega)
  change LiveNow (2334134123533+2507653251072*t)
  rw [eq]
  refine ⟨⟨old,?_,?_⟩,?_⟩
  · rintro (p|p|p)
    · omega
    · have hp := Phase1107GuardedCandidate.cut_phase _ p; omega
    · exact not85 (by omega) p
  · intro p
    have hp := Phase1107AfterTriple.on1107 p; omega
  · rintro ⟨v,_,_,he⟩
    unfold NineCRT.origin NineCRT.idx at he; omega
end ShadowOrientedForwardFresh1037
