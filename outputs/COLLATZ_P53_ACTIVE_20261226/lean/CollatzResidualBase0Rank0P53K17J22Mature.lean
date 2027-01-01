import LTwoK17
import J22Rest28Phase33Q64

namespace CollatzResidualBase0Rank0P53K17J22Mature
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def Cut (i : Nat) := LTwoK17.Rebased i ∨
  J22Rest20Phase33FiveLeaf.Proposed i ∨ J22Rest28Phase33Q64.Proposed i

def Remaining0 := Rest Cut

private theorem route20_phase {i : Nat} (h : J22Rest20Phase33FiveLeaf.Proposed i) :
    i % 2048 = 1021 := by
  obtain ⟨w,rfl⟩ := h
  unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad
  omega

private theorem route28_phase {i : Nat} (h : J22Rest28Phase33Q64.Proposed i) :
    i % 2048 = 1021 := by
  obtain ⟨w,_,rfl⟩ := h
  unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad
  omega

theorem disjoint_j22 {i : Nat} (p : J22Rest20Phase33FiveLeaf.Proposed i)
    (q : J22Rest28Phase33Q64.Proposed i) : False := by
  obtain ⟨v,e⟩ := p
  obtain ⟨w,_,f⟩ := q
  simp only [J22Rest20Phase33FiveLeaf.a, J22Rest20Phase33FiveLeaf.ad,
    J22Rest28Phase33Q64.a, J22Rest28Phase33Q64.ad] at e f
  omega

private theorem source (rem : Remaining0) (j : Nat) (live : LiveNow j)
    (outside : ¬Joint1001.Candidate j) (h167 : j % 2048 ≠ 167)
    (h1021 : j % 2048 ≠ 1021) : Transfer j := by
  apply rem j live
  rintro ((old | bridge) | j20 | j28)
  · exact ((LTwoK17.oldIff j).mp old).elim outside (fun h => h167 (LTwoK17.phaseAll h))
  · exact h1021 (LTwoK17.phaseJ bridge)
  · exact h1021 (route20_phase j20)
  · exact h1021 (route28_phase j28)

open J22Rest28RankedCore TerrasClock GapSkewFast103
open P53Balance (Live)
open GapSeven205Compose (masks)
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



private theorem not85 (b d t : Nat) (h : Avoid85 b d = true) :
    ¬Joint73_1107_85.Cut85 (b+d*t) := by
  rintro ⟨r, hr, u, eq⟩
  have sep := of_decide_eq_true (List.all_eq_true.mp h r hr)
  let g := Nat.gcd d r.d
  have hd : g ∣ d*t := Nat.dvd_trans (Nat.gcd_dvd_left d r.d) (Nat.dvd_mul_right d t)
  have hr' : g ∣ r.d*u := Nat.dvd_trans (Nat.gcd_dvd_right d r.d) (Nat.dvd_mul_right r.d u)
  apply sep
  change b%g = r.a%g
  calc
    b%g = (b+d*t)%g := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
    _ = (r.a+r.d*u)%g := by rw [eq]
    _ = r.a%g := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hr', Nat.add_zero, Nat.mod_mod]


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
    (h85 : Avoid85 b d = true)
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
    · exact not85 b d t h85 e
  · exact affineFlex b d t hf
  · intro m r mem
    exact P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem))
  · exact retain t hr






private theorem noLate (b d t m r v : Nat) (ok : LateOK b d)
    (mem : (m,r) ∈ late) (lt : r<m) (eq : b+d*t=r+m*v) : False := by
  apply P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp ok (m,r) mem))
  rw [eq, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt lt


private theorem exteriorLeaf (rem : Remaining0) (a da b d t : Nat)
    (h : J22Rest28RankedCore.leafCore a da b d = true)
    (hist : ¬Blind2.Removed (b+d*t))
    (hFull : JointGate92V7Last22Guard.Avoid42 b d) (hLate : J22Rest28RankedCore.LateOK b d)
    (h167 : (b+d*t)%2048 ≠ 167) (h1021 : (b+d*t)%2048 ≠ 1021) :
    Transfer (b+d*t) := by
  simp only [leafCore,PortV7WideMainChecks.baseOK,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨hf, hm, hr, h73, h85, h56, hN, hp, hRank⟩ := h
  have outside : ¬ Joint1001.Candidate (b+d*t) := by
    intro active
    rcases active with active|hUV
    · rcases active with active|⟨v,e⟩
      · rcases active with active|⟨v,e⟩
        · rcases active with active|⟨v,e⟩
          · rcases active with active|⟨v,e⟩
            · rcases active with level|new
              · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp level with historical|⟨k,eq⟩
                · exact hist historical
                · exact JointGate92V7Last22Guard.avoid42 b d t hFull ⟨2^41*k, by unfold Full2065.a; omega⟩
              · exact JointGate92V7Last22Guard.avoid42 b d t hFull new
            · exact noLate b d t 880602513408 3921 v hLate (by decide) (by decide) e
          · exact noLate b d t 60183678025728 268033 v hLate (by decide) (by decide) e
        · exact noLate b d t 4760622968832 21201 v hLate (by decide) (by decide) e
      · exact noLate b d t 5015306502144 22335 v hLate (by decide) (by decide) e
    · rcases hUV with ⟨v,e⟩|⟨v,e⟩
      · exact noLate b d t 5283615080448 23529 v hLate (by decide) (by decide) e
      · exact noLate b d t 39582418599936 176277 v hLate (by decide) (by decide) e
  apply localPay b d t (fun live => source rem _ live outside h167 h1021) hf hm hr h73 h85 h56 hN
  intro hc
  exact (P53Three.affineAvoid (t:=t) hp) (Phase1107GuardedCandidate.cut_phase _ hc)

private theorem leaf20 (rem : Remaining0) (w : Nat) (p : Prog) (mem : p ∈ J22Rest20Phase33FiveLeaf.leaves)
    (h167 : (p.a+p.d*w)%2048 ≠ 167) (h1021 : (p.a+p.d*w)%2048 ≠ 1021) :
    Transfer (p.a+p.d*w) := by
  have hc : J22Rest20Phase33FiveLeaf.checks p = true := List.all_eq_true.mp J22Rest20Phase33FiveLeaf.checked _ mem
  simp only [J22Rest20Phase33FiveLeaf.checks,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hl,ho⟩,h42⟩,hlate⟩ := hc
  exact exteriorLeaf rem J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad p.a p.d w hl
    (PortV7ExteriorGuard.notRemoved _ _ _ ho) h42 hlate h167 h1021

open J22Rest20Phase33FiveLeaf in
private theorem route20 (rem : Remaining0) (w : Nat) : Transfer (a+ad*w) := by
  have p0 := leaf20 rem w ⟨98368788516756063,155996093442686976⟩ (by simp [leaves]) (by dsimp; omega) (by dsimp; omega)
  have p1 := leaf20 rem w ⟨99710859943644255,158124389448690432⟩ (by simp [leaves]) (by dsimp; omega) (by dsimp; omega)
  have p2 := leaf20 rem w ⟨531791253032769363,843330077059682304⟩ (by simp [leaves]) (by dsimp; omega) (by dsimp; omega)
  have p3 := leaf20 rem w ⟨51815658148743931,82170781731127296⟩ (by simp [leaves]) (by dsimp; omega) (by dsimp; omega)
  have p4 := leaf20 rem w ⟨2593708290969153,4113178245070848⟩ (by simp [leaves]) (by dsimp; omega) (by dsimp; omega)
  have H0 := shift_meet (xp ⟨3680513171025914877,5836665117072162816⟩) 53 (xp ⟨98368788516756063,155996093442686976⟩) 24 (by decide +kernel) w
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨98368788516756063,155996093442686976⟩) 19 (xp ⟨99710859943644255,158124389448690432⟩) 0 (by decide +kernel) w
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨99710859943644255,158124389448690432⟩) 0 (xp ⟨531791253032769363,843330077059682304⟩) 4 (by decide +kernel) w
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨531791253032769363,843330077059682304⟩) 11 (xp ⟨51815658148743931,82170781731127296⟩) 33 (by decide +kernel) w
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨51815658148743931,82170781731127296⟩) 26 (xp ⟨2593708290969153,4113178245070848⟩) 9 (by decide +kernel) w
  rw [yp_at,xp_at] at H4
  have H5 := shift_meet (yp ⟨2593708290969153,4113178245070848⟩) 17 (yp ⟨3680513171025914877,5836665117072162816⟩) 56 (by decide +kernel) w
  rw [yp_at,yp_at] at H5
  exact fun hx => H5 (p4 (H4 (p3 (H3 (p2 (H2 (p1 (H1 (p0 (H0 (hx)))))))))))
private theorem leaf28 (rem : Remaining0) (w : Nat) (p : Prog) (mem : p ∈ J22Rest28Phase33Q64.leaves)
    (h167 : (p.a+p.d*w)%2048 ≠ 167) (h1021 : (p.a+p.d*w)%2048 ≠ 1021) :
    Transfer (p.a+p.d*w) := by
  have hc : J22Rest28Phase33Q64.checks p = true := List.all_eq_true.mp J22Rest28Phase33Q64.checked _ mem
  simp only [J22Rest28Phase33Q64.checks,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hl,ho⟩,h42⟩,hlate⟩ := hc
  exact exteriorLeaf rem J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad p.a p.d w hl
    (PortV7ExteriorGuard.notRemoved _ _ _ ho) h42 hlate h167 h1021

open J22Rest28Phase33Q64 in
private theorem route28 (rem : Remaining0) (w : Nat) (g : J22Rest28Phase33Q64.Guard w) : Transfer (a+ad*w) := by
  have p0 := leaf28 rem w ⟨137367811877427807,311992186885373952⟩ (by simp [leaves]) (by dsimp; omega) (by dsimp; omega)
  have p1 := leaf28 rem w ⟨139241957305816863,316248778897380864⟩ (by simp [leaves]) (by dsimp; omega) (by dsimp; omega)
  have p2 := leaf28 rem w ⟨742623772297689939,1686660154119364608⟩ (by simp [leaves]) (by dsimp; omega) (by dsimp; omega)
  have p3 := leaf28 rem w ⟨72358353581525755,164341563462254592⟩ (by simp [leaves]) (by dsimp; omega) (by dsimp; omega)
  have p4 := leaf28 rem w ⟨3622002852236865,8226356490141696⟩ (by simp [leaves]) (by dsimp; omega) (by dsimp; omega)
  have H0 := shift_meet (xp ⟨5139679450293955581,11673330234144325632⟩) 53 (xp ⟨137367811877427807,311992186885373952⟩) 24 (by decide +kernel) w
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨137367811877427807,311992186885373952⟩) 19 (xp ⟨139241957305816863,316248778897380864⟩) 0 (by decide +kernel) w
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨139241957305816863,316248778897380864⟩) 0 (xp ⟨742623772297689939,1686660154119364608⟩) 4 (by decide +kernel) w
  rw [yp_at,xp_at] at H2
  have HL := shift_meet (yp ⟨742623772297689939,1686660154119364608⟩) 11 ⟨793026459968285108,1801135623563989452⟩ 0 (by decide +kernel) w
  have HR := shift_meet ⟨88114051107587234,200126180395998828⟩ 0 (xp ⟨72358353581525755,164341563462254592⟩) 33 (by decide +kernel) w
  rw [yp_at] at HL
  rw [xp_at] at HR
  dsimp [Prog.at] at HL HR
  have ev : 793026459968285108+1801135623563989452*w=9*q w+2 := by unfold q; omega
  rw [ev] at HL
  have H3 := fun hx => HR (ReverseQ64.bridge (q w) g (HL hx))
  have H4 := shift_meet (yp ⟨72358353581525755,164341563462254592⟩) 26 (xp ⟨3622002852236865,8226356490141696⟩) 9 (by decide +kernel) w
  rw [yp_at,xp_at] at H4
  have H5 := shift_meet (yp ⟨3622002852236865,8226356490141696⟩) 17 (yp ⟨5139679450293955581,11673330234144325632⟩) 56 (by decide +kernel) w
  rw [yp_at,yp_at] at H5
  exact fun hx => H5 (p4 (H4 (p3 (H3 (p2 (H2 (p1 (H1 (p0 (H0 (hx)))))))))))

theorem restoreRebased (rem : Remaining0) : Rest LTwoK17.Rebased := by
  intro i live outside
  by_cases p : J22Rest20Phase33FiveLeaf.Proposed i
  · obtain ⟨w,rfl⟩ := p
    exact route20 rem w
  by_cases q : J22Rest28Phase33Q64.Proposed i
  · obtain ⟨w,g,rfl⟩ := q
    exact route28 rem w g
  exact rem i live (fun h => h.elim outside (fun e => e.elim p q))

theorem remaining_iff : CollatzResidualBase0Rank0P53J22K17.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i live outside
    exact (LTwoK17.active_iff.mp old) i live (fun e => outside (.inl e))
  · intro rem
    exact LTwoK17.active_iff.mpr (restoreRebased rem)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53J22K17.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬J22Rest20Lag3K17Bridge.Cut i ∧ Cut i) ↔
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ LTwoK17.Union i) ∨
    (J22Rest20Phase33FiveLeaf.Proposed i ∧ ¬J22Rest20Lag3K17Bridge.Proposed i) ∨
    J22Rest28Phase33Q64.Proposed i := by
  constructor
  · rintro ⟨l,o,k|p|q⟩
    · exact .inl ((LTwoK17.active_delta i).mp ⟨l,o,k⟩)
    · exact .inr (.inl ((J22Rest20Phase33FiveLeaf.exact_delta i).mp ⟨l,o,.inr p⟩))
    · exact .inr (.inr q)
  · rintro (k|p|q)
    · obtain ⟨l,o,k⟩ := (LTwoK17.active_delta i).mpr k
      exact ⟨l,o,.inl k⟩
    · obtain ⟨l,o,_⟩ := (J22Rest20Phase33FiveLeaf.exact_delta i).mpr p
      exact ⟨l,o,.inr (.inl p.1)⟩
    · obtain ⟨l,o,_⟩ := (J22Rest28Phase33Q64.exact_delta i).mpr q
      exact ⟨l,o,.inr (.inr q)⟩

end CollatzResidualBase0Rank0P53K17J22Mature
