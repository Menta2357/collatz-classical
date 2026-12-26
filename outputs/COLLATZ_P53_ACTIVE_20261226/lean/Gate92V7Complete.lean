import Gate92V7Ranked

namespace Gate92V7Complete
open CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock GapSkewFast103
open Phase85Unweighted
open GapSeven205Compose (masks)
open P53Balance (Live)
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)
open RebaseJointLast22GuardNo1873 (Delta)
open Gate92V7OnMature (Candidate RemainingCandidate)
open Gate92V7Ranked (WithoutRanked)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem fromV7 (rem : Rest WithoutRanked) (i : Nat)
    (live : LiveNow i) (base : ¬Blind2.Removed i) (full : ¬Full2065.Full i)
    (h167 : i%2048≠167) (h1021 : i%2048≠1021) : Transfer i := by
  let common := Gate92V7Ranked.to_common.mp rem
  by_cases old : Joint1001.Candidate i
  · rcases old with (((((prior|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩)
    · rcases prior with level|h
      · obtain hist|⟨k,eq⟩ := (CollatzResidualBase0Rank0P53Level41.accumulated i).mp level
        · exact (base hist).elim
        · apply (full _).elim
          refine ⟨2^41*k,?_⟩
          rw [eq]
          unfold Full2065.a
          omega
      · exact (full h).elim
    · exact Gate92V7Historical.paid_c common t
    · exact Gate92V7Historical.paid_k common t
    · exact Gate92V7Historical.paid_p common t
    · exact Gate92V7Historical.paid_q common t
    · exact Gate92V7Historical.paid_u common t
    · exact Gate92V7Historical.paid_v common t
  apply rem i live
  rintro (((k|bridge)|j20|j28)|v7)
  · exact ((LTwoK17.oldIff i).mp k).elim old (fun h => h167 (LTwoK17.phaseAll h))
  · exact h1021 (LTwoK17.phaseJ bridge)
  · obtain ⟨w,rfl⟩ := j20
    unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad at h1021
    omega
  · obtain ⟨w,_,rfl⟩ := j28
    unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad at h1021
    omega
  · exact h1021 (PortV7TerminalWideUnion.candidatePhase i v7)

private theorem terminalExterior (rem : Rest WithoutRanked) : PortV7TerminalBlind2.Exterior435 := by
  intro i live old phase
  apply fromV7 rem i live old _ (by omega) (by omega)
  rintro ⟨t,rfl⟩
  unfold Full2065.a at phase
  omega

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

private theorem not56 (b d t : Nat)
    (h : b%Nat.gcd d 49152 ≠ 1107%Nat.gcd d 49152) :
    ¬ Phase1107AdaptiveNet.Cut (b+d*t) := by
  rintro ⟨r, hr, u, eq, _⟩
  have all : Phase1107AdaptiveDirect.rows.all (fun r =>
    decide (r.a%49152=1107 ∧ r.d%49152=0)) = true := by decide +kernel
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp all r hr)
  apply P53Three.affineAvoid (t:=t) h
  change b+d*t=r.a+r.d*u at eq
  have he : (r.a+r.d*u)%49152=1107 := by
    rw [Nat.add_mod,Nat.mul_mod,ha,hd]
    simp
  rw [eq]
  exact he

private theorem notNine (b d t : Nat)
    (h : b%Nat.gcd d 219122084616339456 ≠ 88448257512461395%Nat.gcd d 219122084616339456) :
    ¬ NineCRT.Cut (b+d*t) := by
  rintro ⟨v,_,_,eq⟩
  have eq' : b+d*t=88448257512461395+219122084616339456*v := by
    unfold NineCRT.origin NineCRT.idx at eq
    omega
  apply P53Three.affineAvoid (t:=t) h
  omega

private theorem localPay (b d t : Nat) (ext : LiveNow (b+d*t) → Transfer (b+d*t))
    (hf : AffineFlex b d)
    (hm : masks.all (fun p => decide (b%Nat.gcd d p.1 ≠ p.2%Nat.gcd d p.1))=true)
    (hr : b%Nat.gcd d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd d R107Adaptive.row.d)
    (h73 : b%Nat.gcd d 2048 ≠ 73%Nat.gcd d 2048)
    (h85 : b%Nat.gcd d 2048 ≠ 85%Nat.gcd d 2048)
    (h56 : b%Nat.gcd d 49152 ≠ 1107%Nat.gcd d 49152)
    (hN : b%Nat.gcd d 219122084616339456 ≠ 88448257512461395%Nat.gcd d 219122084616339456)
    (h17 : ¬Phase1107GuardedCandidate.Cut (b+d*t)) : Transfer (b+d*t) := by
  apply give
  · intro l a p q c
    apply ext
    refine ⟨⟨⟨l,a,p,q,c⟩,?_,not56 b d t h56⟩, notNine b d t hN⟩
    rintro (e|e|e)
    · exact P53Three.affineAvoid (t:=t) h73 e
    · exact h17 e
    · have h' : (b+d*t)%2048≠85 := by
        intro he
        exact P53Three.affineAvoid (t:=t) h85 he
      exact not85 h' e
  · exact affineFlex b d t hf
  · intro m r mem
    exact P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem))
  · exact retain t hr





open PortV7WideMainChecks

private def extraLeaf (b s : Nat) : Bool :=
  decide (b%Nat.gcd s 2048 ≠ 167%Nat.gcd s 2048) &&
  decide (b%Nat.gcd s 463856467968 ≠ 2065%Nat.gcd s 463856467968)

private theorem wideGeometry : boxes.all (fun (r,m) =>
    extraLeaf (FF r) (122009559759792*m) &&
    extraLeaf (GG r) (114254951251968*m) &&
    extraLeaf (CC r) (1521681143169024*m)) = true := by decide +kernel

private theorem toPay (a d b s t : Nat) (rem : Rest WithoutRanked)
    (check : leafOK a d b s = true) (extra : extraLeaf b s = true) :
    Transfer (b+s*t) ∧ P53Balance.NewDown (a+d*t) (b+s*t) := by
  simp only [leafOK,baseOK,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at check
  obtain ⟨hf, hm, hr, hOut, h73, h85, h56, hN, hp, hPhase, hRank⟩ := check
  refine ⟨?_, AutoRank.sound _ ⟨a,d,b,s⟩ hRank t⟩
  simp only [extraLeaf,Bool.and_eq_true,decide_eq_true_eq] at extra
  apply localPay b s t (fun live => fromV7 rem _ live
    (PortV7ExteriorGuard.notRemoved b s t hOut)
    (JointGate92V7Last22Guard.avoid42 b s t extra.2)
    (P53Three.affineAvoid (t:=t) extra.1)
    (P53Three.affineAvoid (t:=t) hPhase)) hf hm hr h73 h85 h56 hN
  intro h
  exact (P53Three.affineAvoid (t:=t) hp) (Phase1107GuardedCandidate.cut_phase _ h)

private theorem transferWide (rem : Rest WithoutRanked) (r m t : Nat) (hm : (r,m) ∈ boxes) : Transfer (AA (r+m*t)) := by
  have hc := List.all_eq_true.mp tablePASS (r,m) hm
  simp only [rowOK,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨_,_,hF,hG,hC⟩ := hc
  have hExtra := List.all_eq_true.mp wideGeometry (r,m) hm
  simp only [Bool.and_eq_true,and_assoc] at hExtra
  obtain ⟨gF,gG,gC⟩ := hExtra
  apply PortV7Veto205WideKernel.transferFamily (r+m*t)
  · simpa only [FF,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using
      (toPay _ _ _ _ t rem hF gF).1
  · simpa only [GG,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using
      (toPay _ _ _ _ t rem hG gG).1
  · simpa only [CC,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using
      (toPay _ _ _ _ t rem hC gC).1


theorem payV7 (rem : Rest WithoutRanked) (i : Nat)
    (h : PortV7TerminalWideUnion.Candidate i) : Transfer i := by
  rcases h with terminal|⟨r,m,t,hm,rfl⟩
  · exact PortV7TerminalBlind2.transferExterior (terminalExterior rem) i terminal
  · exact transferWide rem r m t hm

theorem restore (rem : RemainingCandidate) :
    CollatzResidualBase0Rank0P53K17J22Mature.Remaining0 := by
  have v7 := Gate92V7Ranked.to_common.mpr rem
  intro i live old
  by_cases h : PortV7TerminalWideUnion.Candidate i
  · exact payV7 v7 i h
  · exact v7 i live (fun z => z.elim old h)

theorem remaining_iff :
    CollatzResidualBase0Rank0P53K17J22Mature.Remaining0 ↔ RemainingCandidate :=
  ⟨Gate92V7OnMature.restrict,restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  CollatzResidualBase0Rank0P53K17J22Mature.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Cut i ∧ Candidate i) ↔ Delta i ∧ ¬Cut i :=
  Gate92V7OnMature.exact_delta i

end Gate92V7Complete
