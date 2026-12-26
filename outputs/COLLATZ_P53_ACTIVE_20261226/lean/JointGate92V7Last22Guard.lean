import JointGate92V7Bridge6_22
import JointGate92V7Widen8
import JointGate92V7TwoBranches
import JointGate92V7Full2065_512
import JointGate92V7Full2065_510
import JointGate92V7Full2065_508
import JointGate92V7Full2065
import RebaseGate92AndV7Full2065
import PortV7J2Repair4Even
import CollatzResidualBase0Rank0P53Level41
import PortV7J2Repair11
import PortV7J2Repair5
import PortV7J2NetDelta
import PortV7HeldOutJ2
import PortV7WideMainChecks
import PortV7J1OddBlind2
import Blind2
import Net11
import Down273
import PortNightSeparation
import PortNightLive
import Port1021Sister19
namespace JointGate92V7Last22Guard
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge TerrasClock
open GapSkewFast103
open P53Balance (Live)
open GapSeven205Compose (masks)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (NewlyRemoved)
set_option maxHeartbeats 6000000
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





private theorem noNewPort (i : Nat) (h : i%2048=1021 ∨ i%2048=435) : ¬Net11.PortCut i := by
  rintro ⟨⟨p,u⟩,eq⟩
  have hp := Net11.target_phase p u
  change i=Net11.target p u at eq
  rw [←eq] at hp
  cases p <;> simp [Net11.phase] at hp <;> omega

private theorem blindAvoid (i : Nat) (h : i%2048=1021 ∨ i%2048=435) :
    ¬ Blind2.Cut i := by
  rintro ⟨t,rfl⟩
  rcases h with h|h <;> unfold Blind2.O at h <;> omega

private theorem retainedBase (i : Nat) (h : i%2048=1021 ∨ i%2048=435) :
    Blind2.Removed i → Net11.Removed i := by
  rintro (((old|⟨t,rfl⟩)|⟨t,rfl⟩)|b)
  · exact old
  · rcases h with h|h <;> unfold Down273.J at h <;> omega
  · rcases h with h|h <;> unfold Down273.A at h <;> omega
  · exact (blindAvoid i h b).elim


open PortV7WideMainChecks (AA)
def Exterior := ∀ j, LiveNow j → ¬Blind2.Removed j → j%2048≠1021 → ¬ Full2065.Full j → Transfer j
private theorem pay (a d b s t : Nat) (ext : Exterior) (check : PortV7WideMainChecks.leafOK a d b s = true) (h42 : ¬Full2065.Full (b+s*t)) :
    Transfer (b+s*t) ∧ P53Balance.NewDown (a+d*t) (b+s*t) := by
  simp only [PortV7WideMainChecks.leafOK,PortV7WideMainChecks.baseOK,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at check
  obtain ⟨hf, hm, hr, hOut, h73, h85, h56, hN, hp, hPhase, hRank⟩ := check
  refine ⟨?_, AutoRank.sound _ ⟨a,d,b,s⟩ hRank t⟩
  apply localPay b s t (fun hl => ext _ hl (PortV7ExteriorGuard.notRemoved b s t hOut) (P53Three.affineAvoid (t:=t) hPhase) h42) hf hm hr h73 h85 h56 hN
  intro h
  exact (P53Three.affineAvoid (t:=t) hp) (Phase1107GuardedCandidate.cut_phase _ h)




open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
def target (t : Nat) := 4098131463859197+11399736556781568*t
abbrev Active := RebaseGate92AndV7Full2065.Gate
def accepted (_ : Nat) : Prop := True
def target3 (t : Nat) := 5523098533456893+45598946227126272*t
def target6 (t : Nat) := 9797999742249981+45598946227126272*t
def target54 (t : Nat) := 78196419082939389+182395784908505088*t
def target86 (t : Nat) := 123795365310065661+182395784908505088*t
def target118 (t : Nat) := 169394311537191933+182395784908505088*t
def Extra (i : Nat) : Prop :=
  (∃ t, i=target6 t) ∨ (∃ t, i=target54 t) ∨ (∃ t, i=target86 t) ∨ ∃ t, i=target118 t
def edge22 (u : Nat) := 32597472855813117+182395784908505088*u
def guard22 (u : Nat) : Prop := u%32≠20 ∧ u%32≠28
def Candidate (i : Nat) : Prop := JointGate92V7Bridge6_22.Candidate i ∨ ∃ u, guard22 u ∧ i=edge22 u
def Cut (i : Nat) : Prop := Active i ∨ Candidate i

abbrev Avoid42 (b d : Nat) : Prop :=
  b%Nat.gcd d 463856467968 ≠ 2065%Nat.gcd d 463856467968

theorem avoid42 (b d t : Nat) (h : Avoid42 b d) : ¬Full2065.Full (b+d*t) := by
  rintro ⟨k,eq⟩
  apply P53Three.affineAvoid (t:=t) h
  rw [eq]
  unfold Full2065.a
  omega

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

def gateRows : List (Nat×Nat) := [(2089,7247757312),(2587,463856467968),(2427,28991029248),(2661,463856467968),(2593,463856467968),(2203,463856467968),(2251,463856467968),(2347,463856467968),(2367,463856467968),(2517,463856467968),(2521,463856467968),(2571,463856467968),(2395,463856467968),(2557,463856467968),(2433,463856467968)]
abbrev AvoidGate (b d : Nat) : Prop :=
  gateRows.all (fun p => decide (b%Nat.gcd d p.2 ≠ p.1%Nat.gcd d p.2)) = true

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

private theorem payActive (a d b s t : Nat) (ext : Rest Cut)
    (check : PortV7WideMainChecks.leafOK a d b s = true) (h42 : Avoid42 b s)
    (g : AvoidGate b s) : Transfer (b+s*t) :=
  by
    simp only [PortV7WideMainChecks.leafOK,PortV7WideMainChecks.baseOK,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at check
    obtain ⟨hf, hm, hr, hOut, h73, h85, h56, hN, hp, hPhase, _⟩ := check
    have hist := PortV7ExteriorGuard.notRemoved b s t hOut
    have ph := P53Three.affineAvoid (t:=t) hPhase
    have outside : ¬ Cut (b+s*t) := by
      rintro ((old|gate)|recent)
      · rcases old with level|new
        · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp level with historical|⟨k,eq⟩
          · exact hist historical
          · exact avoid42 b s t h42 ⟨2^41*k, by unfold Full2065.a; omega⟩
        · exact avoid42 b s t h42 new
      · exact outsideGate b s t g hist ph gate
      · exact ph (targetPhase _ recent)
    apply localPay b s t (fun hj => ext _ hj outside) hf hm hr h73 h85 h56 hN
    intro h
    exact (P53Three.affineAvoid (t:=t) hp) (Phase1107GuardedCandidate.cut_phase _ h)



theorem uniform (t : Nat) (ext : Rest Cut) : Transfer (target t) := by
  have hp := payActive 4098131463859197 11399736556781568 34656115801363 96402615118848 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq := payActive 4098131463859197 11399736556781568 109530440063571 304679870005248 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨4098131463859197,11399736556781568⟩) 41 (xp ⟨34656115801363,96402615118848⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨34656115801363,96402615118848⟩) 10 (xp ⟨109530440063571,304679870005248⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨109530440063571,304679870005248⟩) 7 (yp ⟨4098131463859197,11399736556781568⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at e2
  exact fun hx => e2 (hq (e1 (hp (e0 hx))))


theorem uniform3 (t : Nat) (ext : Rest Cut) : Transfer (target3 t) := by
  have hp := payActive 5523098533456893 45598946227126272 46706442691219 385610460475392 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hr := payActive 5523098533456893 45598946227126272 560477312294649 4627325525704704 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq := payActive 5523098533456893 45598946227126272 147615423814227 1218719480020992 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨5523098533456893,45598946227126272⟩) 41 (xp ⟨46706442691219,385610460475392⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨46706442691219,385610460475392⟩) 12 (xp ⟨560477312294649,4627325525704704⟩) 14 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨560477312294649,4627325525704704⟩) 12 (xp ⟨147615423814227,1218719480020992⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨147615423814227,1218719480020992⟩) 7 (yp ⟨5523098533456893,45598946227126272⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  exact fun hx => e3 (hq (e2 (hr (e1 (hp (e0 hx))))))

theorem alive3 (t : Nat) : LiveNow (target3 t) := by
  unfold target3
  exact (PortNightLive.alive _ _ t (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (Or.inr (by omega)) (by omega)).1

theorem fresh3 (t : Nat) : ¬Full2065.Candidate (target3 t) := by
  rintro (old|new)
  · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp old with historical|⟨k,eq⟩
    · exact PortV7ExteriorGuard.notRemoved 5523098533456893 45598946227126272 t
        (by unfold PortV7ExteriorGuard.Avoids; decide +kernel) historical
    · have h := congrArg (fun x : Nat => x%2048) eq
      change target3 t%2048=(2065+1020031160299843366158336*k)%2048 at h
      unfold target3 at h
      omega
  · exact avoid42 5523098533456893 45598946227126272 t (by decide +kernel) new

theorem alive (t : Nat) : LiveNow (target t) := by
  unfold target
  exact (PortNightLive.alive _ _ t (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (Or.inr (by omega)) (by omega)).1

theorem fresh (t : Nat) : ¬Full2065.Candidate (target t) := by
  rintro (old|new)
  · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp old with historical|⟨k,eq⟩
    · exact PortV7ExteriorGuard.notRemoved 4098131463859197 11399736556781568 t
        (by unfold PortV7ExteriorGuard.Avoids; decide +kernel) historical
    · have h := congrArg (fun x : Nat => x%2048) eq
      change target t%2048=(2065+1020031160299843366158336*k)%2048 at h
      unfold target at h
      omega
  · exact avoid42 4098131463859197 11399736556781568 t (by decide +kernel) new


theorem uniform6 (t : Nat) (ext : Rest Cut) : Transfer (target6 t) := by
  have hp := payActive 9797999742249981 45598946227126272 82857423360787 385610460475392 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hr := payActive 9797999742249981 45598946227126272 31071533760295 144603922678272 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq := payActive 9797999742249981 45598946227126272 261870375066195 1218719480020992 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨9797999742249981,45598946227126272⟩) 41 (xp ⟨82857423360787,385610460475392⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨82857423360787,385610460475392⟩) 11 (xp ⟨31071533760295,144603922678272⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨31071533760295,144603922678272⟩) 7 (xp ⟨261870375066195,1218719480020992⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨261870375066195,1218719480020992⟩) 7 (yp ⟨9797999742249981,45598946227126272⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  exact fun hx => e3 (hq (e2 (hr (e1 (hp (e0 hx))))))

theorem alive6 (t : Nat) : LiveNow (target6 t) := by
  unfold target6
  exact (PortNightLive.alive _ _ t (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (Or.inr (by omega)) (by omega)).1

theorem fresh6 (t : Nat) : ¬Full2065.Candidate (target6 t) := by
  rintro (old|new)
  · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp old with historical|⟨k,eq⟩
    · exact PortV7ExteriorGuard.notRemoved 9797999742249981 45598946227126272 t
        (by unfold PortV7ExteriorGuard.Avoids; decide +kernel) historical
    · have h := congrArg (fun x : Nat => x%2048) eq
      change target6 t%2048=(2065+1020031160299843366158336*k)%2048 at h
      unfold target6 at h
      omega
  · exact avoid42 9797999742249981 45598946227126272 t (by decide +kernel) new

theorem uniform54 (t : Nat) (ext : Rest Cut) : Transfer (target54 t) := by
  have hp := payActive 78196419082939389 182395784908505088 661273114073875 1542441841901568 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hr := payActive 78196419082939389 182395784908505088 247977417777703 578415690713088 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq := payActive 78196419082939389 182395784908505088 2089949595097683 4874877920083968 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨78196419082939389,182395784908505088⟩) 41 (xp ⟨661273114073875,1542441841901568⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨661273114073875,1542441841901568⟩) 11 (xp ⟨247977417777703,578415690713088⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨247977417777703,578415690713088⟩) 7 (xp ⟨2089949595097683,4874877920083968⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨2089949595097683,4874877920083968⟩) 7 (yp ⟨78196419082939389,182395784908505088⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  exact fun hx => e3 (hq (e2 (hr (e1 (hp (e0 hx))))))

theorem alive54 (t : Nat) : LiveNow (target54 t) := by
  unfold target54
  exact (PortNightLive.alive _ _ t (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (Or.inr (by omega)) (by omega)).1

theorem fresh54 (t : Nat) : ¬Full2065.Candidate (target54 t) := by
  rintro (old|new)
  · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp old with historical|⟨k,eq⟩
    · exact PortV7ExteriorGuard.notRemoved 78196419082939389 182395784908505088 t
        (by unfold PortV7ExteriorGuard.Avoids; decide +kernel) historical
    · have h := congrArg (fun x : Nat => x%2048) eq
      change target54 t%2048=(2065+1020031160299843366158336*k)%2048 at h
      unfold target54 at h
      omega
  · exact avoid42 78196419082939389 182395784908505088 t (by decide +kernel) new

theorem uniform86 (t : Nat) (ext : Rest Cut) : Transfer (target86 t) := by
  have hp := payActive 123795365310065661 182395784908505088 1046883574549267 1542441841901568 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hr := payActive 123795365310065661 182395784908505088 392581340455975 578415690713088 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq := payActive 123795365310065661 182395784908505088 3308669075118675 4874877920083968 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨123795365310065661,182395784908505088⟩) 41 (xp ⟨1046883574549267,1542441841901568⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨1046883574549267,1542441841901568⟩) 11 (xp ⟨392581340455975,578415690713088⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨392581340455975,578415690713088⟩) 7 (xp ⟨3308669075118675,4874877920083968⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨3308669075118675,4874877920083968⟩) 7 (yp ⟨123795365310065661,182395784908505088⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  exact fun hx => e3 (hq (e2 (hr (e1 (hp (e0 hx))))))

theorem alive86 (t : Nat) : LiveNow (target86 t) := by
  unfold target86
  exact (PortNightLive.alive _ _ t (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (Or.inr (by omega)) (by omega)).1

theorem fresh86 (t : Nat) : ¬Full2065.Candidate (target86 t) := by
  rintro (old|new)
  · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp old with historical|⟨k,eq⟩
    · exact PortV7ExteriorGuard.notRemoved 123795365310065661 182395784908505088 t
        (by unfold PortV7ExteriorGuard.Avoids; decide +kernel) historical
    · have h := congrArg (fun x : Nat => x%2048) eq
      change target86 t%2048=(2065+1020031160299843366158336*k)%2048 at h
      unfold target86 at h
      omega
  · exact avoid42 123795365310065661 182395784908505088 t (by decide +kernel) new

theorem uniform118 (t : Nat) (ext : Rest Cut) : Transfer (target118 t) := by
  have hp := payActive 169394311537191933 182395784908505088 1432494035024659 1542441841901568 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hr := payActive 169394311537191933 182395784908505088 537185263134247 578415690713088 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq := payActive 169394311537191933 182395784908505088 4527388555139667 4874877920083968 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨169394311537191933,182395784908505088⟩) 41 (xp ⟨1432494035024659,1542441841901568⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨1432494035024659,1542441841901568⟩) 11 (xp ⟨537185263134247,578415690713088⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨537185263134247,578415690713088⟩) 7 (xp ⟨4527388555139667,4874877920083968⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨4527388555139667,4874877920083968⟩) 7 (yp ⟨169394311537191933,182395784908505088⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  exact fun hx => e3 (hq (e2 (hr (e1 (hp (e0 hx))))))

theorem alive118 (t : Nat) : LiveNow (target118 t) := by
  unfold target118
  exact (PortNightLive.alive _ _ t (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (Or.inr (by omega)) (by omega)).1

theorem fresh118 (t : Nat) : ¬Full2065.Candidate (target118 t) := by
  rintro (old|new)
  · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp old with historical|⟨k,eq⟩
    · exact PortV7ExteriorGuard.notRemoved 169394311537191933 182395784908505088 t
        (by unfold PortV7ExteriorGuard.Avoids; decide +kernel) historical
    · have h := congrArg (fun x : Nat => x%2048) eq
      change target118 t%2048=(2065+1020031160299843366158336*k)%2048 at h
      unfold target118 at h
      omega
  · exact avoid42 169394311537191933 182395784908505088 t (by decide +kernel) new


def p22 (u : Nat) := 275662653598483+1542441841901568*u
def b22 (u : Nat) := 87221386490145+488038239039168*u
def allowed22 := (List.range 32).filter fun r => decide (r≠20 ∧ r≠28)
def checks22 (r : Nat) : Bool :=
  PortV7WideMainChecks.leafOK (edge22 r) (182395784908505088*32) (p22 r) (1542441841901568*32) &&
  PortV7WideMainChecks.leafOK (edge22 r) (182395784908505088*32) (b22 r) (488038239039168*32) &&
  decide (AvoidGate (p22 r) (1542441841901568*32)) &&
  decide (AvoidGate (b22 r) (488038239039168*32)) &&
  decide (Avoid42 (p22 r) (1542441841901568*32)) &&
  decide (Avoid42 (b22 r) (488038239039168*32)) &&
  decide (p22 r%2048≠1873 ∧ b22 r%2048≠1873)
theorem check_table : allowed22.all checks22=true := by decide +kernel

theorem uniformLast22 (t : Nat) (guard : guard22 t) (ext : Rest Cut) :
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
  have ep := payActive (edge22 r) (182395784908505088*32) (p22 r) (1542441841901568*32) u ext hp np gp
  have eb := payActive (edge22 r) (182395784908505088*32) (b22 r) (488038239039168*32) u ext hb nb gb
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

theorem aliveLast22 (t : Nat) : LiveNow (edge22 t) := by
  unfold edge22
  exact (PortNightLive.alive _ _ t (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (Or.inr (by omega)) (by omega)).1

theorem freshLast22 (t : Nat) : ¬Full2065.Candidate (edge22 t) := by
  rintro (old|new)
  · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp old with historical|⟨k,eq⟩
    · exact PortV7ExteriorGuard.notRemoved 32597472855813117 182395784908505088 t
        (by unfold PortV7ExteriorGuard.Avoids; decide +kernel) historical
    · have h := congrArg (fun x : Nat => x%2048) eq
      change edge22 t%2048=(2065+1020031160299843366158336*k)%2048 at h
      unfold edge22 at h
      omega
  · exact avoid42 32597472855813117 182395784908505088 t (by decide +kernel) new

theorem restore_gate : Rest Active ↔ Rest Cut := by
  constructor
  · intro prev i hi hn
    exact prev i hi (fun old => hn (.inl old))
  · intro ext i hi old
    by_cases h : Candidate i
    · rcases h with ((⟨t,_,rfl⟩|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩)|⟨t,guard,rfl⟩
      · exact uniform t ext
      · exact uniform3 t ext
      · exact uniform6 t ext
      · exact uniform54 t ext
      · exact uniform86 t ext
      · exact uniform118 t ext
      · exact uniformLast22 t guard ext
    · exact ext i hi (fun q => q.elim old h)

theorem remaining_iff : CollatzResidualBase0Rank0P53Full2065.Remaining0 ↔ Rest Cut :=
  RebaseGate92AndV7Full2065.gate_remaining_iff.trans restore_gate

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬ Full2065.Candidate i ∧ Cut i) ↔
      (PortV7TerminalWideUnion.Candidate i ∨ SixGate.Cut i ∨ RankGate.Cut i) ∨ Candidate i := by
  constructor
  · rintro ⟨hl,hn,hg|v⟩
    · exact .inl ((RebaseGate92AndV7Full2065.gate_exact_delta i).mp ⟨hl,hn,hg⟩)
    · exact .inr v
  · rintro (g|old|⟨t,h,rfl⟩)
    · obtain ⟨hl,hn,hg⟩ := (RebaseGate92AndV7Full2065.gate_exact_delta i).mpr g
      exact ⟨hl,hn,.inl hg⟩
    · obtain ⟨hl,hn,_⟩ := (JointGate92V7Bridge6_22.exact_delta i).mpr (.inr old)
      exact ⟨hl,hn,.inr (.inl old)⟩
    · exact ⟨aliveLast22 t,freshLast22 t,.inr (.inr ⟨t,h,rfl⟩)⟩

theorem convergence_iff : (∀ n : Nat, 0 < n → Converges n) ↔ Rest Cut :=
  CollatzResidualBase0Rank0P53Full2065.convergence_iff_remaining.trans remaining_iff


theorem full_branch (w : Nat) : Candidate (target w) := .inl (JointGate92V7Bridge6_22.full_branch w)
theorem full_branch3 (w : Nat) : Candidate (target3 w) := .inl (JointGate92V7Bridge6_22.full_branch3 w)

end JointGate92V7Last22Guard
