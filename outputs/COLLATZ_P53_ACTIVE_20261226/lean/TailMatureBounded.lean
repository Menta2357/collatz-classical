import TailRankRestoreRecent
import CollatzResidualBase0Rank0P53K17J22Mature
namespace TailMatureBounded
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open P53Balance (NewDown weights522)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def AllLive (a : Nat) := ∀ j, LiveNow j → NewDown a j → Transfer j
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







private theorem exteriorLeaf (a da b d t : Nat) (get : AllLive (a+da*t))
    (h : J22Rest28RankedCore.leafCore a da b d = true) : Transfer (b+d*t) := by
  simp only [leafCore,PortV7WideMainChecks.baseOK,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨hf, hm, hr, h73, h85, h56, hN, hp, hRank⟩ := h
  apply localPay b d t (fun live => get _ live (AutoRank.sound weights522 ⟨a,da,b,d⟩ hRank t)) hf hm hr h73 h85 h56 hN
  intro hc
  exact (P53Three.affineAvoid (t:=t) hp) (Phase1107GuardedCandidate.cut_phase _ hc)

private theorem leaf20 (w : Nat) (get : AllLive (J22Rest20Phase33FiveLeaf.a+J22Rest20Phase33FiveLeaf.ad*w)) (p : Prog)
    (mem : p ∈ J22Rest20Phase33FiveLeaf.leaves) : Transfer (p.a+p.d*w) := by
  have hc : J22Rest20Phase33FiveLeaf.checks p = true := List.all_eq_true.mp J22Rest20Phase33FiveLeaf.checked _ mem
  simp only [J22Rest20Phase33FiveLeaf.checks,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hl,ho⟩,h42⟩,hlate⟩ := hc
  exact exteriorLeaf _ _ _ _ _ get hl
open J22Rest20Phase33FiveLeaf in
theorem route20 (w : Nat) (get : AllLive (a+ad*w)) : Transfer (a+ad*w) := by
  have p0 := leaf20 w get ⟨98368788516756063,155996093442686976⟩ (by simp [leaves])
  have p1 := leaf20 w get ⟨99710859943644255,158124389448690432⟩ (by simp [leaves])
  have p2 := leaf20 w get ⟨531791253032769363,843330077059682304⟩ (by simp [leaves])
  have p3 := leaf20 w get ⟨51815658148743931,82170781731127296⟩ (by simp [leaves])
  have p4 := leaf20 w get ⟨2593708290969153,4113178245070848⟩ (by simp [leaves])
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

private theorem leaf28 (w : Nat) (get : AllLive (J22Rest28Phase33Q64.a+J22Rest28Phase33Q64.ad*w)) (p : Prog)
    (mem : p ∈ J22Rest28Phase33Q64.leaves) : Transfer (p.a+p.d*w) := by
  have hc : J22Rest28Phase33Q64.checks p = true := List.all_eq_true.mp J22Rest28Phase33Q64.checked _ mem
  simp only [J22Rest28Phase33Q64.checks,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hl,ho⟩,h42⟩,hlate⟩ := hc
  exact exteriorLeaf _ _ _ _ _ get hl
open J22Rest28Phase33Q64 in
theorem route28 (w : Nat) (get : AllLive (a+ad*w)) (g : J22Rest28Phase33Q64.Guard w) : Transfer (a+ad*w) := by
  have p0 := leaf28 w get ⟨137367811877427807,311992186885373952⟩ (by simp [leaves])
  have p1 := leaf28 w get ⟨139241957305816863,316248778897380864⟩ (by simp [leaves])
  have p2 := leaf28 w get ⟨742623772297689939,1686660154119364608⟩ (by simp [leaves])
  have p3 := leaf28 w get ⟨72358353581525755,164341563462254592⟩ (by simp [leaves])
  have p4 := leaf28 w get ⟨3622002852236865,8226356490141696⟩ (by simp [leaves])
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


theorem restore (i : Nat)
    (cut : J22Rest20Phase33FiveLeaf.Proposed i ∨ J22Rest28Phase33Q64.Proposed i)
    (get : AllLive i) : Transfer i := by
  rcases cut with ⟨w,rfl⟩|⟨w,g,rfl⟩
  · exact route20 w get
  · exact route28 w get g
#print axioms restore
end TailMatureBounded
