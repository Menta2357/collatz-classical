import ShadowPort
import K16Iff
namespace ShadowHeights
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768



open Rest28Shadow34 (a ad m)

open Rest28Triple (Get)

private theorem outsideDelta (b d t : Nat) (hg : AvoidGate b d)
    (ph : (b+d*t)%2048≠1021) : ¬Delta (b+d*t) := by
  have no (x y v : Nat) (mem : (x,y) ∈ gateRows) (hxy : x<y) (eq : b+d*t=x+y*v) : False := by
    apply P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hg (x,y) mem))
    rw [eq]
    rw [Nat.add_mod x (y*v) y, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hxy
  rintro ((v7|six|nine)|recent)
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

  · apply ph
    rcases recent with ((⟨t,_,e⟩|⟨t,e⟩)|⟨t,e⟩|⟨t,e⟩|⟨t,e⟩|⟨t,e⟩)|⟨t,_,e⟩
    all_goals simp only [JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3,
      JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54,
      JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118,
      JointGate92V7Last22Guard.edge22] at e
    all_goals omega

private theorem prior_extra_phase {i : Nat} (h : K17FirstTwo.Extra i) : i%2048=167 := by
  rcases h with (v|x|p|f)|⟨n,rfl⟩
  · exact V16K17.phase v
  · exact XHK17.phase x
  · exact PortXHK17.phase p
  · exact FiveXHK17.phase f
  · dsimp [PartitionK17.org,InputK17.org,Early146.mt]
    omega

private theorem new_extra_phase {i : Nat} (h : Rest28Triple.Extra i) : i%2048=1021 := by
  obtain ⟨n,_,rfl⟩ := h
  unfold a ad
  omega

theorem pay {a w : Nat} {p : Prog}
    (ok : Var167.checkLeaf (1000000000000000000000000000000,1000000000000000000000000000000) p)
    (price : NewDown a (p.at w))
    (off : p.at w%2048≠167 ∧ p.at w%2048≠1021)
    (gate : AvoidGate p.a p.d) (get : Get a) : Transfer (p.at w) := by
  apply Var167.port ok
  rintro i live old rfl _
  apply get _ live
  · rintro ((prior|priorExtra)|newExtra)
    · rcases prior with ((((c|j)|j|j)|delta)|e)
      · rcases LTwoK17.splitAll c with x|y
        · exact old x
        · exact off.1 (LTwoK17.phaseAll y)
      · exact off.2 (LTwoK17.phaseJ j)
      · obtain ⟨v,e⟩ := j
        apply off.2
        unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad at e
        omega
      · obtain ⟨v,_,e⟩ := j
        apply off.2
        unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad at e
        omega
      · exact outsideDelta p.a p.d w gate off.2 delta
      · exact off.1 (JointK17.phase e)
    · exact off.1 (prior_extra_phase priorExtra)
    · exact off.2 (new_extra_phase newExtra)
  · exact price

def p : Prog := ⟨3*2^44-53,3*2^44⟩
def y : Prog := ⟨9*2^38-8,9*2^38⟩
def target : Prog := ⟨3*(9*2^38-8)-2,3*(9*2^38)⟩

private theorem floorWt (ss : List AutoRank.Sector) (x : Nat) : 1≤AutoRank.wt ss x := by
  induction ss with
  | nil => exact Nat.le_refl _
  | cons g gs ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem price (w n : Nat) (h : y.at n ≤ m w) : NewDown (a+ad*w) (p.at n) := by
  have high : AutoRank.high weights522 p.a p.d=1 := by decide +kernel
  have hj : AutoRank.wt weights522 (p.at n) ≤ 1 :=
    Nat.le_trans (AutoRank.upper weights522 p.a p.d n) (Nat.le_of_eq high)
  have low := Nat.mul_le_mul_right (2*(a+ad*w)+1) (floorWt weights522 (a+ad*w))
  have hi := Nat.mul_le_mul_right (2*p.at n+1) hj
  have big : 1000*(m w+8)<a+ad*w := by unfold a ad m; omega
  have small : 3*p.at n ≤ 64*(y.at n+8) := by dsimp [p,y,Prog.at]; omega
  unfold NewDown P53Balance.newRank AutoRank.rank
  rw [Nat.one_mul] at low hi
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 low))
  clear low hi high hj
  omega

theorem link (w n : Nat) (h : y.at n ≤ m w) (get : Get (a+ad*w)) :
    Converges (y.at n) → Converges (3*y.at n-2) := by
  have j : Transfer (p.at n) := pay (by decide +kernel) (price w n h)
    (by dsimp [p,Prog.at]; omega) (by decide +kernel) get
  have e := shift_meet y 6 (xp p) 12 (by decide +kernel) n
  have f := shift_meet (yp p) 44 target 38 (by decide +kernel) n
  rw [xp_at] at e
  rw [yp_at] at f
  rw [show 3*y.at n-2=target.at n by dsimp [target,y,Prog.at]; omega]
  exact fun g => f (j (e g))

def Domain (w H K B : Nat) : Prop :=
  m w=1+4^H*B ∧ 2^(K+8) ∣ 3^H*B+9

def Guard (w : Nat) := ∃ H K B, 0<H ∧ 30≤K ∧ Domain w H K B
def Extra (i : Nat) := ∃ w, Guard w ∧ i=a+ad*w

private theorem cancel (H B : Nat) (h : 9 ∣ 4^H*B) : 9 ∣ B := by
  induction H with
  | zero => simpa only [Nat.pow_zero,Nat.one_mul] using h
  | succ H ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    apply ih
    omega

private theorem smallMod (v : Nat) (d : (4*(v%9))%9=0) : v%9=0 := by omega

private theorem scale (x v : Nat) (hv : x+9=274877906944*v) (d : v%9=0) :
    ∃ n, 1+x=y.at n := by
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero d
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨k,?_⟩
    dsimp only [y,Prog.at]
    omega

theorem canonical {w H K B : Nat} (hk : 30≤K) (g : Domain w H K B) :
    ∃ n, 1+3^H*B=y.at n ∧ y.at n ≤ m w := by
  obtain ⟨e,bit⟩ := g
  have hb : 9 ∣ B := cancel H B (by unfold m at e; omega)
  have hc : 9 ∣ 3^H*B := Nat.dvd_mul_left_of_dvd hb _
  have hd : 2^38 ∣ 3^H*B+9 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) bit
  have le : 3^H*B ≤ 4^H*B := Nat.mul_le_mul_right B (Nat.pow_le_pow_left (by decide) H)
  obtain ⟨v,hv⟩ := hd
  have d : (2^38*v)%9=0 := by
    rw [← hv]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add hc (Nat.dvd_refl 9))
  rw [Nat.mul_mod, show 2^38%9=4 by decide] at d
  obtain ⟨n,en⟩ := scale _ v hv (smallMod v d)
  refine ⟨n,en,?_⟩
  rw [← en,e]
  exact Nat.add_le_add_left le 1

theorem transfer {w H K B : Nat} (hk : 30≤K) (g : Domain w H K B)
    (get : Get (a+ad*w)) : Transfer (a+ad*w) := by
  apply Rest28Triple.route w _ get
  obtain ⟨n,en,hn⟩ := canonical hk g
  rw [g.1,show 3*(1+4^H*B)-2=1+3*(4^H*B) by omega]
  apply Rest28Triple.normalize
  rw [en]
  exact link w n hn get

theorem disjoint {i : Nat} (h : Extra i) : ¬ShadowPort.Extra i := by
  obtain ⟨w,⟨H,K,B,hH,_,e,_⟩,rfl⟩ := h
  rintro ⟨u,eq⟩
  have ew : w=ShadowPort.W u := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel eq)
  rw [ew] at e
  have := ShadowPort.corridor u
  cases H with
  | zero => omega
  | succ H => rw [Nat.pow_succ',Nat.mul_assoc] at e; omega

private theorem oddmul {x y : Nat} (hx : x%2=1) (hy : y%2=1) : x*y%2=1 := by
  rw [Nat.mul_mod,hx,hy]
private theorem odd3 (n : Nat) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; exact oddmul ih (by decide)

-- Lift a linear congruence by one bit, preserving a nonnegative quotient.
private theorem solve (A D r k : Nat) (odd : D%2=1) :
    ∃ x v : Nat, A+D*x=r+2^k*v := by
  induction k with
  | zero =>
    have hd : 1*r ≤ D*r := Nat.mul_le_mul_right r (by omega)
    exact ⟨r,A+D*r-r,by simp only [Nat.pow_zero,Nat.one_mul]; omega⟩
  | succ k ih =>
    obtain ⟨x,v,hv⟩ := ih
    rw [Nat.pow_succ]
    by_cases he : v%2=0
    · refine ⟨x,v/2,?_⟩
      rw [Nat.mul_assoc,show 2*(v/2)=v by omega,hv]
    · refine ⟨x+2^k,(v+D)/2,?_⟩
      rw [Nat.mul_add,← Nat.add_assoc,hv,Nat.mul_assoc,
        show 2*((v+D)/2)=v+D by omega,Nat.mul_add,Nat.add_assoc,
        Nat.mul_comm D (2^k)]

private theorem line {A D r m x v : Nat} (e : A+D*x=r+m*v) (s : Nat) :
    A+D*(x+m*s)=r+m*(v+D*s) := by
  rw [Nat.mul_add,← Nat.add_assoc,e,Nat.mul_add m v, Nat.add_assoc]
  congr 1
  ac_rfl


theorem crt (H K : Nat) :
    ∃ w₀ : Nat, ∀ u : Nat, ∃ B, Domain (w₀+4^H*2^(K+8)*u) H K B := by
  let D : Nat := 19383245667680019896796723
  obtain ⟨x,b,E⟩ := solve 16334580866182086835901665 D 1 (2*H) (by decide +kernel)
  rw [Nat.pow_mul] at E
  change 16334580866182086835901665+D*x=1+4^H*b at E

  obtain ⟨v,k,eq⟩ := solve (3^H*b+9) (3^H*D) 0 (K+8) (oddmul (odd3 H) (by decide +kernel))
  refine ⟨x+4^H*v,?_⟩
  intro u
  let j := v+2^(K+8)*u
  refine ⟨b+D*j,?_,?_⟩
  · rw [show x+4^H*v+4^H*2^(K+8)*u=x+4^H*j by
          unfold j
          rw [Nat.mul_add (4^H) v,Nat.add_assoc,Nat.mul_assoc (4^H) (2^(K+8))]]
    exact line E j
  · refine ⟨k+3^H*D*u,?_⟩
    have q := line eq u
    rw [Nat.zero_add] at q
    rw [Nat.mul_add,← Nat.mul_assoc (3^H) D j]
    unfold j
    omega

theorem allHeights (H K : Nat) (hk : 30≤K) :
    ∃ w₀ : Nat, ∀ u : Nat, let w := w₀+4^H*2^(K+8)*u;
      (∃ B, Domain w H K B) ∧ LiveNow (a+ad*w) ∧ ¬K17FirstTwo.Candidate (a+ad*w) ∧
      (Get (a+ad*w) → Transfer (a+ad*w)) := by
  obtain ⟨w₀,pw⟩ := crt H K
  refine ⟨w₀,?_⟩
  intro u
  obtain ⟨B,h⟩ := pw u
  have f := Rest28Mixed.fresh (w₀+4^H*2^(K+8)*u)
  exact ⟨⟨B,h⟩,f.1,f.2,transfer hk h⟩

end ShadowHeights
