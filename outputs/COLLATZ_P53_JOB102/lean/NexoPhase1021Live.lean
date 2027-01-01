import Job99WholeEvenRest28Delta1021
namespace NexoPhase1021Live
open Mask167
open RankedUnion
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
set_option maxHeartbeats 800000000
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




open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
set_option maxHeartbeats 800000000
set_option maxRecDepth 32768



open Rest28Shadow34 (a ad m)

open Rest28Triple (Get)

open Q19Exact
theorem alive {w : Nat} {p : Prog} (s : checkLeaf p) (sep : separate p)
    (ng : ¬Fusion701Pruned.NeighborGuard (p.at w))
    (dr : ¬Base0Direct27.Direct (p.at w))
    (fv : ¬CollatzResidualBase0Rank0A11Favorable.Removed (p.at w)) :
    LiveNow (p.at w) ∧ ¬Joint1001.Candidate (p.at w) := by
  obtain ⟨hf,hm,hr,hp,hc,hs⟩ := s
  have hn : ∀ m n, (m,n) ∈ masks → (p.at w)%m≠n :=
    fun m n mem => P53Three.affineAvoid (t:=w) (of_decide_eq_true (List.all_eq_true.mp hm (m,n) mem))
  have old : WasPending (p.at w) := before (affineFlex _ _ w hf) hn (retain w hr) ng dr fv
  have ho := no_old (r:=0) (w:=w) (p:=p) ⟨by decide,by decide,by omega⟩ hc (.inl hs)
  obtain ⟨a73,a85,a1107,_,a1793,a149⟩ := hp
  have avoidRow := avoids sep w
  have s73 := notPhase (p:=p) (n:=73) w a73
  have s85 := notPhase (p:=p) (n:=85) w a85
  have s1107 := notPhase (p:=p) (n:=1107) w a1107
  have s1793 := notPhase (p:=p) (n:=1793) w a1793
  have s149 := notPhase (p:=p) (n:=149) w a149
  refine ⟨?_,?_⟩
  all_goals clear hs ng dr fv hn hr hm hf hc
  all_goals generalize eqi : p.at w = i at *
  · refine ⟨⟨old,?_,?_⟩,?_⟩
    · rintro (e|e|e)
      · exact s73 (by omega)
      · have := Phase1107GuardedCandidate.cut_phase _ e; exact s1107 (by omega)
      · exact not85 s85 e
    · intro e
      have := Phase1107AfterTriple.on1107 e
      exact s1107 (by omega)
    · rintro ⟨y,_,_,he⟩
      unfold NineCRT.origin NineCRT.idx at he
      exact s1107 (by omega)
  · rintro (prev|uv)
    · rcases prev with prev|⟨t,eq⟩
      · rcases prev with prev|⟨t,eq⟩
        · rcases prev with prev|⟨t,eq⟩
          · rcases prev with prev|⟨t,eq⟩
            · rcases prev with prev|⟨t,eq⟩
              · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp prev with prev|⟨t,eq⟩
                · rcases prev with (((prev|net)|⟨t,eq⟩)|⟨t,eq⟩)|⟨t,eq⟩
                  · exact ho prev
                  · obtain ⟨⟨u,t⟩,eq⟩ := net
                    change i=Net11.target u t at eq
                    cases u
                    · exact avoidRow 113749 196608 t (by decide) eq
                    · exact avoidRow 15445 196608 t (by decide) eq
                    · exact avoidRow 198045 221184 t (by decide) eq
                    · exact avoidRow 187677 221184 t (by decide) eq
                    · exact avoidRow 170397 221184 t (by decide) eq
                    · exact avoidRow 133533 221184 t (by decide) eq
                    · exact avoidRow 40221 221184 t (by decide) eq
                    · exact avoidRow 15801 221184 t (by decide) eq
                    · exact avoidRow 14073 221184 t (by decide) eq
                    · exact avoidRow 17403 294912 t (by decide) eq
                    · exact avoidRow 52219 1769472 t (by decide) eq
                  · exact avoidRow 342289 463856467968 t (by decide) eq
                  · exact avoidRow 105 143327232 t (by decide) eq
                  · exact avoidRow 2053 463856467968 t (by decide) eq
                · exact avoidRow 2065 1020031160299843366158336 t (by decide) eq
              · exact avoidRow 2065 463856467968 t (by decide) eq
            · exact avoidRow 3921 880602513408 t (by decide) eq
          · apply s1793; rw [eq]; unfold No1873.k; omega
        · exact avoidRow 21201 4760622968832 t (by decide) eq
      · exact avoidRow 22335 5015306502144 t (by decide) eq
    · rcases uv with ⟨t,eq⟩|⟨t,eq⟩
      · exact avoidRow 23529 5283615080448 t (by decide) eq
      · apply s149; rw [eq]; unfold No1855.v; omega


theorem exclusions (i : Nat) (ph : i%2048=1021) :
    ¬Fusion701Pruned.NeighborGuard i ∧ ¬Base0Direct27.Direct i ∧ ¬CollatzResidualBase0Rank0A11Favorable.Removed i := by
  refine ⟨?_,?_,?_⟩
  · rintro (⟨a,k,c,e,g,_⟩|⟨a,k,c,e,g,_⟩)
    · omega
    · have h : 32*4^k*c=32*(4^k*c) := by ac_rfl
      rw [h] at g
      omega
  · rintro ⟨s,rev,h,c,pre,_,_,_⟩
    cases pre <;> omega
  · rintro ⟨_,_,s,h,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega
theorem livePhase (p : Prog) (w : Nat) (h : checkLeaf p) (sep : separate p)
   (ph : (p.at w)%2048=1021) : LiveNow (p.at w) ∧ ¬Joint1001.Candidate (p.at w) := by
  obtain ⟨ng,dr,fv⟩:=exclusions _ ph
  exact alive h sep ng dr fv
#print axioms livePhase
end NexoPhase1021Live
