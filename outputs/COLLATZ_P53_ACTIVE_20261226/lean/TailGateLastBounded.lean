import TailGateExtend
namespace TailGateLastBounded
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge TerrasClock GapSkewFast103
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open TailMatureBounded (AllLive)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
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






private theorem payActive (a d b s t : Nat) (get : AllLive (a+d*t))
    (check : PortV7WideMainChecks.leafOK a d b s = true) : Transfer (b+s*t) := by
  simp only [PortV7WideMainChecks.leafOK,PortV7WideMainChecks.baseOK,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at check
  obtain ⟨hf, hm, hr, hOut, h73, h85, h56, hN, hp, hPhase, hRank⟩ := check
  apply localPay b s t (fun live => get _ live (AutoRank.sound weights522 ⟨a,d,b,s⟩ hRank t)) hf hm hr h73 h85 h56 hN
  intro h
  exact (P53Three.affineAvoid (t:=t) hp) (Phase1107GuardedCandidate.cut_phase _ h)

open JointGate92V7Last22Guard in
theorem uniform (t : Nat) (get : AllLive (target t)) : Transfer (target t) := by
  have hp := payActive 4098131463859197 11399736556781568 34656115801363 96402615118848 t get (by decide +kernel)
  have hq := payActive 4098131463859197 11399736556781568 109530440063571 304679870005248 t get (by decide +kernel)
  have e0 := shift_meet (xp ⟨4098131463859197,11399736556781568⟩) 41 (xp ⟨34656115801363,96402615118848⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨34656115801363,96402615118848⟩) 10 (xp ⟨109530440063571,304679870005248⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨109530440063571,304679870005248⟩) 7 (yp ⟨4098131463859197,11399736556781568⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at e2
  exact fun hx => e2 (hq (e1 (hp (e0 hx))))

open JointGate92V7Last22Guard in
theorem uniform3 (t : Nat) (get : AllLive (target3 t)) : Transfer (target3 t) := by
  have hp := payActive 5523098533456893 45598946227126272 46706442691219 385610460475392 t get (by decide +kernel)
  have hr := payActive 5523098533456893 45598946227126272 560477312294649 4627325525704704 t get (by decide +kernel)
  have hq := payActive 5523098533456893 45598946227126272 147615423814227 1218719480020992 t get (by decide +kernel)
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
theorem uniform6 (t : Nat) (get : AllLive (target6 t)) : Transfer (target6 t) := by
  have hp := payActive 9797999742249981 45598946227126272 82857423360787 385610460475392 t get (by decide +kernel)
  have hr := payActive 9797999742249981 45598946227126272 31071533760295 144603922678272 t get (by decide +kernel)
  have hq := payActive 9797999742249981 45598946227126272 261870375066195 1218719480020992 t get (by decide +kernel)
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
theorem uniform54 (t : Nat) (get : AllLive (target54 t)) : Transfer (target54 t) := by
  have hp := payActive 78196419082939389 182395784908505088 661273114073875 1542441841901568 t get (by decide +kernel)
  have hr := payActive 78196419082939389 182395784908505088 247977417777703 578415690713088 t get (by decide +kernel)
  have hq := payActive 78196419082939389 182395784908505088 2089949595097683 4874877920083968 t get (by decide +kernel)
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
theorem uniform86 (t : Nat) (get : AllLive (target86 t)) : Transfer (target86 t) := by
  have hp := payActive 123795365310065661 182395784908505088 1046883574549267 1542441841901568 t get (by decide +kernel)
  have hr := payActive 123795365310065661 182395784908505088 392581340455975 578415690713088 t get (by decide +kernel)
  have hq := payActive 123795365310065661 182395784908505088 3308669075118675 4874877920083968 t get (by decide +kernel)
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
theorem uniform118 (t : Nat) (get : AllLive (target118 t)) : Transfer (target118 t) := by
  have hp := payActive 169394311537191933 182395784908505088 1432494035024659 1542441841901568 t get (by decide +kernel)
  have hr := payActive 169394311537191933 182395784908505088 537185263134247 578415690713088 t get (by decide +kernel)
  have hq := payActive 169394311537191933 182395784908505088 4527388555139667 4874877920083968 t get (by decide +kernel)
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
theorem uniformLast22 (t : Nat) (guard : guard22 t) (get : AllLive (edge22 t)) :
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
  have eo : edge22 t=edge22 r+(182395784908505088*32)*u := by rw [er]; unfold edge22; omega
  rw [eo] at get
  have ep := payActive (edge22 r) (182395784908505088*32) (p22 r) (1542441841901568*32) u get hp
  have eb := payActive (edge22 r) (182395784908505088*32) (b22 r) (488038239039168*32) u get hb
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


theorem restore (i : Nat) (h : JointGate92V7Last22Guard.Candidate i) (get : AllLive i) : Transfer i := by
  rcases h with ((⟨t,_,rfl⟩|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩)|⟨t,guard,rfl⟩
  · exact uniform t get
  · exact uniform3 t get
  · exact uniform6 t get
  · exact uniform54 t get
  · exact uniform86 t get
  · exact uniform118 t get
  · exact uniformLast22 t guard get


#print axioms restore
end TailGateLastBounded
