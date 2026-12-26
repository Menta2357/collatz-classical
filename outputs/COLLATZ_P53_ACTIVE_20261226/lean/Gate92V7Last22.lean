import Gate92V7Historical

namespace Gate92V7Last22
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge TerrasClock GapSkewFast103
open P53Balance (Live)
open GapSeven205Compose (masks)
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open Gate92V7OnMature (RemainingCandidate)
open RebaseJointLast22GuardNo1873 (Delta)
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem fromCommon (rem : RemainingCandidate) (i : Nat)
    (live : LiveNow i) (legacy : ¬JointGate92V7Last22Guard.Cut i)
    (h167 : i%2048≠167) (h1021 : i%2048≠1021) : Transfer i := by
  by_cases old : Joint1001.Candidate i
  · rcases old with (((((full|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩)
    · exact (legacy (.inl (.inl full))).elim
    · exact Gate92V7Historical.paid_c rem t
    · exact Gate92V7Historical.paid_k rem t
    · exact Gate92V7Historical.paid_p rem t
    · exact Gate92V7Historical.paid_q rem t
    · exact Gate92V7Historical.paid_u rem t
    · exact Gate92V7Historical.paid_v rem t
  apply rem i live
  rintro (((k|bridge)|j20|j28)|delta)
  · exact ((LTwoK17.oldIff i).mp k).elim old (fun h => h167 (LTwoK17.phaseAll h))
  · exact h1021 (LTwoK17.phaseJ bridge)
  · obtain ⟨w,rfl⟩ := j20
    unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad at h1021
    omega
  · obtain ⟨w,_,rfl⟩ := j28
    unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad at h1021
    omega
  · rcases delta with (v7|six|nine)|recent
    · exact legacy (.inl (.inr (.inl (.inr v7))))
    · exact legacy (.inl (.inr (.inr (.inl six))))
    · exact legacy (.inl (.inr (.inr (.inr nine))))
    · exact legacy (.inr recent)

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





open JointGate92V7Last22Guard in
private theorem targetPhase (i : Nat) (h : Candidate i) : i%2048=1021 := by
  rcases h with ((⟨t,_,rfl⟩|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩)|⟨t,_,rfl⟩
  · unfold JointGate92V7Bridge6_22.target
    omega
  · unfold JointGate92V7Bridge6_22.target3
    omega
  · unfold JointGate92V7Bridge6_22.target6
    omega
  · unfold JointGate92V7Bridge6_22.target54
    omega
  · unfold JointGate92V7Bridge6_22.target86
    omega
  · unfold JointGate92V7Bridge6_22.target118
    omega
  · unfold edge22
    omega

open JointGate92V7Last22Guard in
private theorem outsideGate (b d t : Nat) (hg : AvoidGate b d)
    (hb : ¬Blind2.Removed (b+d*t)) (ph : (b+d*t)%2048≠1021) :
    ¬RankGate.AllRemoved (b+d*t) := by
  have no (x y v : Nat) (mem : (x,y) ∈ gateRows) (hxy : x<y) (eq : b+d*t=x+y*v) : False := by
    apply P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hg (x,y) mem))
    rw [eq]
    rw [Nat.add_mod x (y*v) y, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hxy
  rintro ((old|v7)|six|nine)
  · exact hb old
  · exact ph (PortV7TerminalWideUnion.candidatePhase _ v7)
  · obtain ⟨p,v,eq⟩ := six
    cases p <;> simp only [SixGate.origin] at eq
    · exact no 2089 7247757312 v (by decide) (by decide) eq
    · exact no 2587 463856467968 v (by decide) (by decide) eq
    · exact no 2427 28991029248 v (by decide) (by decide) eq
    · exact no 2661 463856467968 v (by decide) (by decide) eq
    · exact no 2593 463856467968 v (by decide) (by decide) eq
    · exact no 2203 463856467968 v (by decide) (by decide) eq
  · obtain ⟨p,v,eq⟩ := nine
    cases p <;> simp only [RankGate.origin] at eq
    · exact no 2251 463856467968 v (by decide) (by decide) eq
    · exact no 2347 463856467968 v (by decide) (by decide) eq
    · exact no 2367 463856467968 v (by decide) (by decide) eq
    · exact no 2517 463856467968 v (by decide) (by decide) eq
    · exact no 2521 463856467968 v (by decide) (by decide) eq
    · exact no 2571 463856467968 v (by decide) (by decide) eq
    · exact no 2395 463856467968 v (by decide) (by decide) eq
    · exact no 2557 463856467968 v (by decide) (by decide) eq
    · exact no 2433 463856467968 v (by decide) (by decide) eq

open JointGate92V7Last22Guard in
private theorem payActive (a d b s t : Nat) (rem : RemainingCandidate)
    (check : PortV7WideMainChecks.leafOK a d b s = true) (h42 : Avoid42 b s)
    (g : AvoidGate b s) (h167 : b%Nat.gcd s 2048 ≠ 167%Nat.gcd s 2048) : Transfer (b+s*t) :=
  by
    simp only [PortV7WideMainChecks.leafOK,PortV7WideMainChecks.baseOK,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at check
    obtain ⟨hf, hm, hr, hOut, h73, h85, h56, hN, hp, hPhase, _⟩ := check
    have hist := PortV7ExteriorGuard.notRemoved b s t hOut
    have ph := P53Three.affineAvoid (t:=t) hPhase
    have outside : ¬ JointGate92V7Last22Guard.Cut (b+s*t) := by
      rintro ((old|gate)|recent)
      · rcases old with level|new
        · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp level with historical|⟨k,eq⟩
          · exact hist historical
          · exact avoid42 b s t h42 ⟨2^41*k, by unfold Full2065.a; omega⟩
        · exact avoid42 b s t h42 new
      · exact outsideGate b s t g hist ph gate
      · exact ph (targetPhase _ recent)
    apply localPay b s t (fun hj => fromCommon rem _ hj outside (P53Three.affineAvoid (t:=t) h167) ph) hf hm hr h73 h85 h56 hN
    intro h
    exact (P53Three.affineAvoid (t:=t) hp) (Phase1107GuardedCandidate.cut_phase _ h)



open JointGate92V7Last22Guard in
theorem uniform (t : Nat) (rem : RemainingCandidate) : Transfer (target t) := by
  have hp := payActive 4098131463859197 11399736556781568 34656115801363 96402615118848 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq := payActive 4098131463859197 11399736556781568 109530440063571 304679870005248 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨4098131463859197,11399736556781568⟩) 41 (xp ⟨34656115801363,96402615118848⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨34656115801363,96402615118848⟩) 10 (xp ⟨109530440063571,304679870005248⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨109530440063571,304679870005248⟩) 7 (yp ⟨4098131463859197,11399736556781568⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at e2
  exact fun hx => e2 (hq (e1 (hp (e0 hx))))

open JointGate92V7Last22Guard in
theorem uniform3 (t : Nat) (rem : RemainingCandidate) : Transfer (target3 t) := by
  have hp := payActive 5523098533456893 45598946227126272 46706442691219 385610460475392 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hr := payActive 5523098533456893 45598946227126272 560477312294649 4627325525704704 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq := payActive 5523098533456893 45598946227126272 147615423814227 1218719480020992 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨5523098533456893,45598946227126272⟩) 41 (xp ⟨46706442691219,385610460475392⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨46706442691219,385610460475392⟩) 12 (xp ⟨560477312294649,4627325525704704⟩) 14 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨560477312294649,4627325525704704⟩) 12 (xp ⟨147615423814227,1218719480020992⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨147615423814227,1218719480020992⟩) 7 (yp ⟨5523098533456893,45598946227126272⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  exact fun hx => e3 (hq (e2 (hr (e1 (hp (e0 hx))))))

open JointGate92V7Last22Guard in
theorem uniform6 (t : Nat) (rem : RemainingCandidate) : Transfer (target6 t) := by
  have hp := payActive 9797999742249981 45598946227126272 82857423360787 385610460475392 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hr := payActive 9797999742249981 45598946227126272 31071533760295 144603922678272 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq := payActive 9797999742249981 45598946227126272 261870375066195 1218719480020992 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨9797999742249981,45598946227126272⟩) 41 (xp ⟨82857423360787,385610460475392⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨82857423360787,385610460475392⟩) 11 (xp ⟨31071533760295,144603922678272⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨31071533760295,144603922678272⟩) 7 (xp ⟨261870375066195,1218719480020992⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨261870375066195,1218719480020992⟩) 7 (yp ⟨9797999742249981,45598946227126272⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  exact fun hx => e3 (hq (e2 (hr (e1 (hp (e0 hx))))))

open JointGate92V7Last22Guard in
theorem uniform54 (t : Nat) (rem : RemainingCandidate) : Transfer (target54 t) := by
  have hp := payActive 78196419082939389 182395784908505088 661273114073875 1542441841901568 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hr := payActive 78196419082939389 182395784908505088 247977417777703 578415690713088 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq := payActive 78196419082939389 182395784908505088 2089949595097683 4874877920083968 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨78196419082939389,182395784908505088⟩) 41 (xp ⟨661273114073875,1542441841901568⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨661273114073875,1542441841901568⟩) 11 (xp ⟨247977417777703,578415690713088⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨247977417777703,578415690713088⟩) 7 (xp ⟨2089949595097683,4874877920083968⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨2089949595097683,4874877920083968⟩) 7 (yp ⟨78196419082939389,182395784908505088⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  exact fun hx => e3 (hq (e2 (hr (e1 (hp (e0 hx))))))

open JointGate92V7Last22Guard in
theorem uniform86 (t : Nat) (rem : RemainingCandidate) : Transfer (target86 t) := by
  have hp := payActive 123795365310065661 182395784908505088 1046883574549267 1542441841901568 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hr := payActive 123795365310065661 182395784908505088 392581340455975 578415690713088 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq := payActive 123795365310065661 182395784908505088 3308669075118675 4874877920083968 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨123795365310065661,182395784908505088⟩) 41 (xp ⟨1046883574549267,1542441841901568⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨1046883574549267,1542441841901568⟩) 11 (xp ⟨392581340455975,578415690713088⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨392581340455975,578415690713088⟩) 7 (xp ⟨3308669075118675,4874877920083968⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨3308669075118675,4874877920083968⟩) 7 (yp ⟨123795365310065661,182395784908505088⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  exact fun hx => e3 (hq (e2 (hr (e1 (hp (e0 hx))))))

open JointGate92V7Last22Guard in
theorem uniform118 (t : Nat) (rem : RemainingCandidate) : Transfer (target118 t) := by
  have hp := payActive 169394311537191933 182395784908505088 1432494035024659 1542441841901568 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hr := payActive 169394311537191933 182395784908505088 537185263134247 578415690713088 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq := payActive 169394311537191933 182395784908505088 4527388555139667 4874877920083968 t rem (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨169394311537191933,182395784908505088⟩) 41 (xp ⟨1432494035024659,1542441841901568⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨1432494035024659,1542441841901568⟩) 11 (xp ⟨537185263134247,578415690713088⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨537185263134247,578415690713088⟩) 7 (xp ⟨4527388555139667,4874877920083968⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨4527388555139667,4874877920083968⟩) 7 (yp ⟨169394311537191933,182395784908505088⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  exact fun hx => e3 (hq (e2 (hr (e1 (hp (e0 hx))))))

open JointGate92V7Last22Guard in
private theorem phase_table : allowed22.all (fun r =>
    decide ((p22 r)%Nat.gcd (1542441841901568*32) 2048 ≠ 167%Nat.gcd (1542441841901568*32) 2048) &&
    decide ((b22 r)%Nat.gcd (488038239039168*32) 2048 ≠ 167%Nat.gcd (488038239039168*32) 2048)) = true :=
  by decide +kernel

open JointGate92V7Last22Guard in
theorem uniformLast22 (t : Nat) (guard : guard22 t) (rem : RemainingCandidate) :
    Transfer (edge22 t) := by
  let r := t%32
  let u := t/32
  have er : t=r+32*u := by dsimp [r,u]; omega
  have hr : r∈allowed22 := by
    unfold allowed22
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by dsimp [r]; omega),?_⟩
    have H : r≠20 ∧ r≠28 := guard
    simp [H.1,H.2]
  have checks := List.all_eq_true.mp check_table _ hr
  simp only [checks22,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at checks
  obtain ⟨hp,hb,gp,gb,np,nb,_⟩ := checks
  have hc := List.all_eq_true.mp phase_table _ hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have ep := payActive (edge22 r) (182395784908505088*32) (p22 r) (1542441841901568*32) u rem hp np gp hc.1
  have eb := payActive (edge22 r) (182395784908505088*32) (b22 r) (488038239039168*32) u rem hb nb gb hc.2
  have eP : p22 t=p22 r+(1542441841901568*32)*u := by rw [er]; unfold p22; omega
  have eB : b22 t=b22 r+(488038239039168*32)*u := by rw [er]; unfold b22; omega
  rw [←eP] at ep
  rw [←eB] at eb
  have e0 := shift_meet (xp ⟨32597472855813117,182395784908505088⟩) 41 (xp ⟨275662653598483,1542441841901568⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨275662653598483,1542441841901568⟩) 11 (xp ⟨87221386490145,488038239039168⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨87221386490145,488038239039168⟩) 0 (yp ⟨32597472855813117,182395784908505088⟩) 45 (by decide +kernel) t
  rw [yp_at,yp_at] at e2
  exact fun hx => e2 (eb (e1 (ep (e0 hx))))


theorem payLast22 (rem : RemainingCandidate) (i : Nat)
    (h : JointGate92V7Last22Guard.Candidate i) : Transfer i := by
  rcases h with ((⟨t,_,rfl⟩|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩)|⟨t,guard,rfl⟩
  · exact uniform t rem
  · exact uniform3 t rem
  · exact uniform6 t rem
  · exact uniform54 t rem
  · exact uniform86 t rem
  · exact uniform118 t rem
  · exact uniformLast22 t guard rem

def GateCore (i : Nat) : Prop :=
  PortV7TerminalWideUnion.Candidate i ∨ SixGate.Cut i ∨ RankGate.Cut i

def WithoutLast22 (i : Nat) : Prop := Cut i ∨ GateCore i

theorem restore_gate (rem : RemainingCandidate) : Rest WithoutLast22 := by
  intro i live outside
  by_cases h : JointGate92V7Last22Guard.Candidate i
  · exact payLast22 rem i h
  · exact rem i live (fun z => z.elim (fun a => outside (.inl a))
      (fun a => a.elim (fun g => outside (.inr g)) h))

theorem remaining_iff_last22 : Rest WithoutLast22 ↔ RemainingCandidate := by
  constructor
  · intro prev i live outside
    exact prev i live (fun z => z.elim (fun old => outside (.inl old))
      (fun gate => outside (.inr (.inl gate))))
  · exact restore_gate

end Gate92V7Last22
