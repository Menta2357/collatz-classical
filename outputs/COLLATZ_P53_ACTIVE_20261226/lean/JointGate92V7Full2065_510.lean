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
namespace JointGate92V7Full2065_510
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
open PortV7J2NetDelta (target)
abbrev Active := RebaseGate92AndV7Full2065.Gate
def accepted (t : Nat) : Prop :=
  JointGate92V7Full2065_508.accepted t ∨ ∃ v, t=242+256*v
def Candidate (i : Nat) : Prop := ∃ t, accepted t ∧ i=target t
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
  obtain ⟨t,_,rfl⟩ := h
  unfold PortV7J2NetDelta.target PortV7HeldOutJ2.target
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


def gateCheck (p : Nat×Nat) : Bool :=
  let (r,m) := p
  decide (AvoidGate (PortV7HeldOutJ2.source0 r) (61004779879896*m)) &&
  decide (AvoidGate (PortV7HeldOutJ2.source1 r) (1521681143169024*m))
theorem gateTable : PortV7HeldOutJ2.boxes.all gateCheck = true := by decide +kernel

def level42Check (p : Nat×Nat) : Bool :=
  let (r,m) := p
  decide (Avoid42 (PortV7HeldOutJ2.source0 r) (61004779879896*m)) &&
  decide (Avoid42 (PortV7HeldOutJ2.source1 r) (1521681143169024*m))

theorem level42Table : PortV7HeldOutJ2.boxes.all level42Check = true := by decide +kernel

theorem mainRoute (r m t : Nat) (mem : (r,m) ∈ PortV7HeldOutJ2.boxes) (ext : Rest Cut) :
    Transfer (target (r+m*t)) := by
  have H := List.all_eq_true.mp PortV7HeldOutJ2.tablePASS (r,m) mem
  have Q := List.all_eq_true.mp level42Table (r,m) mem
  simp only [PortV7HeldOutJ2.rowOK,Bool.and_eq_true] at H
  simp only [level42Check,Bool.and_eq_true,decide_eq_true_eq] at Q
  have G := List.all_eq_true.mp gateTable (r,m) mem
  simp only [gateCheck,Bool.and_eq_true,decide_eq_true_eq] at G
  apply PortV7HeldOutJ2.core
  · simpa only [PortV7HeldOutJ2.source0,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using payActive _ _ _ _ t ext H.1 Q.1 G.1
  · simpa only [PortV7HeldOutJ2.source1,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using payActive _ _ _ _ t ext H.2 Q.2 G.2

theorem repairRoute (t : Nat) (ext : Rest Cut) : Transfer (target (38+256*t)) := by
  have f := payActive 1736858088094657533 11673330234144325632 46420870680861267 311992186885373952 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g := payActive 1736858088094657533 11673330234144325632 52223479515968925 350991210246045696 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h := payActive 1736858088094657533 11673330234144325632 57960642069442995 389550372651270144 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨1736858088094657533,11673330234144325632⟩) 47 (xp ⟨46420870680861267,311992186885373952⟩) 18 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨46420870680861267,311992186885373952⟩) 25 (xp ⟨52223479515968925,350991210246045696⟩) 22 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨52223479515968925,350991210246045696⟩) 14 (xp ⟨57960642069442995,389550372651270144⟩) 30 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨57960642069442995,389550372651270144⟩) 19 (yp ⟨1736858088094657533,11673330234144325632⟩) 35 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  have E : 1736858088094657533+11673330234144325632*t=target (38+256*t) := by
    unfold target PortV7HeldOutJ2.target
    omega
  rw [←E]
  exact fun hx => e3 (h (e2 (g (e1 (f (e0 hx))))))

theorem repair11 (t : Nat) (ext : Rest Cut) : Transfer (target (11+64*t)) := by
  have h0 := payActive 505686539962248189 2918332558536081408 150341174333109 867623536069632 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 := payActive 505686539962248189 2918332558536081408 15204875310331293 87747802561511424 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := payActive 505686539962248189 2918332558536081408 16875251203879347 97387593162817536 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨505686539962248189,2918332558536081408⟩) 53 (xp ⟨150341174333109,867623536069632⟩) 8 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨150341174333109,867623536069632⟩) 0 (xp ⟨15204875310331293,87747802561511424⟩) 13 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨15204875310331293,87747802561511424⟩) 14 (xp ⟨16875251203879347,97387593162817536⟩) 30 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨16875251203879347,97387593162817536⟩) 19 (yp ⟨505686539962248189,2918332558536081408⟩) 35 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  have E : 505686539962248189+2918332558536081408*t=target (11+64*t) := by
    unfold target PortV7HeldOutJ2.target
    omega
  rw [←E]
  exact fun hx => e3 (h2 (e2 (h1 (e1 (h0 (e0 hx))))))

theorem repair5 (t : Nat) (ext : Rest Cut) : Transfer (target (5+16*t)) := by
  have h0 := payActive 232092862599490557 729583139634020352 2616944557571101 8226356490141696 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 := payActive 232092862599490557 729583139634020352 6978518820189597 21936950640377856 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := payActive 232092862599490557 729583139634020352 7745164344865203 24346898290704384 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨232092862599490557,729583139634020352⟩) 51 (xp ⟨2616944557571101,8226356490141696⟩) 16 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨2616944557571101,8226356490141696⟩) 18 (xp ⟨6978518820189597,21936950640377856⟩) 21 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨6978518820189597,21936950640377856⟩) 14 (xp ⟨7745164344865203,24346898290704384⟩) 30 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨7745164344865203,24346898290704384⟩) 19 (yp ⟨232092862599490557,729583139634020352⟩) 35 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  have E : 232092862599490557+729583139634020352*t=target (5+16*t) := by
    unfold target PortV7HeldOutJ2.target
    omega
  rw [←E]
  exact fun hx => e3 (h2 (e2 (h1 (e1 (h0 (e0 hx))))))

theorem repair4 (t : Nat) (ext : Rest Cut) : Transfer (target (4+8*t)) := by
  have h0 := payActive 186493916372364285 364791569817010176 4984408360147539 9749755840167936 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 := payActive 186493916372364285 364791569817010176 5607459405165981 10968475320188928 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := payActive 186493916372364285 364791569817010176 6223483201696179 12173449145352192 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨186493916372364285,364791569817010176⟩) 47 (xp ⟨4984408360147539,9749755840167936⟩) 18 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨4984408360147539,9749755840167936⟩) 23 (xp ⟨5607459405165981,10968475320188928⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨5607459405165981,10968475320188928⟩) 14 (xp ⟨6223483201696179,12173449145352192⟩) 30 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨6223483201696179,12173449145352192⟩) 19 (yp ⟨186493916372364285,364791569817010176⟩) 35 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  have E : 186493916372364285+364791569817010176*t=target (4+8*t) := by
    unfold target PortV7HeldOutJ2.target
    omega
  rw [←E]
  exact fun hx => e3 (h2 (e2 (h1 (e1 (h0 (e0 hx))))))

theorem repair58 (t : Nat) (ext : Rest Cut) : Transfer (target (58+128*t)) := by
  have h0 := payActive 2648837012637182973 5836665117072162816 37800106014443797 83291859462684672 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 := payActive 2648837012637182973 5836665117072162816 79644667816441245 175495605123022848 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := payActive 2648837012637182973 5836665117072162816 88394264932823475 194775186325635072 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨2648837012637182973,5836665117072162816⟩) 50 (xp ⟨37800106014443797,83291859462684672⟩) 9 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨37800106014443797,83291859462684672⟩) 15 (xp ⟨79644667816441245,175495605123022848⟩) 24 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨79644667816441245,175495605123022848⟩) 14 (xp ⟨88394264932823475,194775186325635072⟩) 30 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨88394264932823475,194775186325635072⟩) 19 (yp ⟨2648837012637182973,5836665117072162816⟩) 35 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  have E : 2648837012637182973+5836665117072162816*t=target (58+128*t) := by
    unfold target PortV7HeldOutJ2.target
    omega
  rw [←E]
  exact fun hx => e3 (h2 (e2 (h1 (e1 (h0 (e0 hx))))))

theorem repair14 (t : Nat) (ext : Rest Cut) : Transfer (target (14+16*t)) := by
  have h0 := payActive 642483378643627005 729583139634020352 9168529324145941 10411482432835584 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 := payActive 642483378643627005 729583139634020352 19318053555402141 21936950640377856 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := payActive 642483378643627005 729583139634020352 21440294633386419 24346898290704384 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨642483378643627005,729583139634020352⟩) 50 (xp ⟨9168529324145941,10411482432835584⟩) 9 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨9168529324145941,10411482432835584⟩) 12 (xp ⟨19318053555402141,21936950640377856⟩) 21 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨19318053555402141,21936950640377856⟩) 14 (xp ⟨21440294633386419,24346898290704384⟩) 30 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨21440294633386419,24346898290704384⟩) 19 (yp ⟨642483378643627005,729583139634020352⟩) 35 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  have E : 642483378643627005+729583139634020352*t=target (14+16*t) := by
    unfold target PortV7HeldOutJ2.target
    omega
  rw [←E]
  exact fun hx => e3 (h2 (e2 (h1 (e1 (h0 (e0 hx))))))


theorem repair242 (t : Nat) (ext : Rest Cut) : Transfer (target (242+256*t)) := by
  have hp := payActive 11039043118428417021 11673330234144325632 93352387550846227 98716277881700352 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq := payActive 11039043118428417021 11673330234144325632 295039644605143635 311992186885373952 t ext (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e0 := shift_meet (xp ⟨11039043118428417021,11673330234144325632⟩) 41 (xp ⟨93352387550846227,98716277881700352⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨93352387550846227,98716277881700352⟩) 10 (xp ⟨295039644605143635,311992186885373952⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨295039644605143635,311992186885373952⟩) 7 (yp ⟨11039043118428417021,11673330234144325632⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at e2
  have E : 11039043118428417021+11673330234144325632*t=target (242+256*t) := by
    unfold target PortV7HeldOutJ2.target
    omega
  rw [←E]
  exact fun hx => e2 (hq (e1 (hp (e0 hx))))

theorem fresh (t : Nat) : ¬Full2065.Candidate (target t) := by
  rintro (old|new)
  · exact PortV7J2Union501.fresh t old
  · exact avoid42 4098131463859197 45598946227126272 t (by decide +kernel) new

theorem restore_gate : Rest Active ↔ Rest Cut := by
  constructor
  · intro prev i hi hn
    exact prev i hi (fun old => hn (.inl old))
  · intro ext i hi old
    by_cases h : Candidate i
    · obtain ⟨t,choice,rfl⟩ := h
      rcases choice with ((((⟨r,m,v,hm,rfl⟩ | ⟨v,rfl⟩) | ⟨v,rfl⟩ | ⟨v,rfl⟩) | ⟨v,rfl⟩) | ⟨v,rfl⟩ | ⟨v,rfl⟩) | ⟨v,rfl⟩
      · exact mainRoute r m v hm ext
      · exact repairRoute v ext
      · exact repair11 v ext
      · exact repair5 v ext
      · exact repair4 v ext
      · exact repair58 v ext
      · exact repair14 v ext
      · exact repair242 v ext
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
  · rintro (g|⟨t,h,rfl⟩)
    · obtain ⟨hl,hn,hg⟩ := (RebaseGate92AndV7Full2065.gate_exact_delta i).mpr g
      exact ⟨hl,hn,.inl hg⟩
    · exact ⟨PortV7J2NetDelta.alive t,fresh t,.inr ⟨t,h,rfl⟩⟩

theorem convergence_iff : (∀ n : Nat, 0 < n → Converges n) ↔ Rest Cut :=
  CollatzResidualBase0Rank0P53Full2065.convergence_iff_remaining.trans remaining_iff

def residues : List Nat := (List.range 512).filter fun w =>
  PortV7HeldOutJ2.boxes.any (fun p => w%p.2==p.1) ||
    w%256==38 || w%64==11 || w%16==5 || w%8==4 || w%128==58 || w%16==14 || w%256==242
theorem count510 : residues.length = 510 := by decide +kernel
theorem complement : (List.range 512).filter (fun w => !(
    PortV7HeldOutJ2.boxes.any (fun p => w%p.2==p.1) ||
      w%256==38 || w%64==11 || w%16==5 || w%8==4 || w%128==58 || w%16==14 || w%256==242)) =
    [153,409] := by decide +kernel
end JointGate92V7Full2065_510
