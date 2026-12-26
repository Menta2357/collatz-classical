import Rest28Shadow34
import K16Iff
namespace Rest28Triple
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
set_option maxHeartbeats 0
set_option maxRecDepth 32768



open Rest28Shadow34 (a ad m)

theorem mid (w : Nat) : Converges (5594+9216*w) → Converges (3*(5594+9216*w)-1) := by
  have adj : ForwardQ64.AdjGuard (1180+1944*w) := by
    refine Or.inl ⟨590+972*w,by omega,0,591+972*w,?_,Or.inl ?_⟩
    all_goals simp only [Nat.pow_zero,Nat.one_mul]; omega
  have bef : ForwardQ64.Before37 (787+1296*w) := by
    refine Or.inr ⟨393+648*w,by omega,?_⟩
    rwa [show 3*(393+648*w)+1=1180+1944*w by omega]
  have lift : Lift37Q64.Guard (787+1296*w) := by
    refine ⟨0,786+1296*w,?_,Or.inl ?_⟩
    · simp only [Nat.pow_zero,Nat.one_mul]; omega
    · rwa [show 1+3^0*(786+1296*w)=787+1296*w by simp only [Nat.pow_zero,Nat.one_mul]; omega]
  have ex : Offset2Expanded.Guard (1574+2592*w) := by
    refine ⟨0,1573+2592*w,?_,Or.inl ⟨787+1296*w,?_,lift⟩⟩
    all_goals simp only [Nat.pow_zero,Nat.one_mul]; omega

  rw [show 3*(5594+9216*w)-1=16781+27648*w by omega]
  have f0 := shift_meet ⟨5594,9216⟩ 2 ⟨4196,6912⟩ 0 (by decide +kernel) w
  dsimp only [Prog.at] at f0
  have f1 := shift_meet ⟨4196,6912⟩ 1 ⟨2098,3456⟩ 0 (by decide +kernel) w
  dsimp only [Prog.at] at f1
  have f2 := shift_meet ⟨2098,3456⟩ 2 ⟨1574,2592⟩ 0 (by decide +kernel) w
  dsimp only [Prog.at] at f2
  have f3 := Offset2Expanded.rule _ ex
  rw [show 3*(1574+2592*w)-2=4720+7776*w by omega] at f3
  have f4 := shift_meet ⟨4720,7776⟩ 0 ⟨6293,10368⟩ 2 (by decide +kernel) w
  dsimp only [Prog.at] at f4
  have f5 := shift_meet ⟨6293,10368⟩ 0 ⟨12586,20736⟩ 1 (by decide +kernel) w
  dsimp only [Prog.at] at f5
  have f6 := shift_meet ⟨12586,20736⟩ 0 ⟨16781,27648⟩ 2 (by decide +kernel) w
  dsimp only [Prog.at] at f6
  exact fun hx => f6 ( f5 ( f4 ( f3 ( f2 ( f1 ( f0 (hx)))))))

theorem triple (w : Nat) : Converges (1243+2048*w) → Converges (27*(1243+2048*w)-1) := by
  have g3 : ForwardQ64.MinusGuard (1865+3072*w) := by
    refine ⟨1,466+768*w,?_,?_⟩
    · simp only [Nat.pow_one]; omega
    · simp only [Nat.pow_one]; unfold ReverseQ64.Terminal; omega
  have g1 : ForwardQ64.MinusGuard (11187+18432*w) := by
    refine ⟨0,11186+18432*w,?_,?_⟩
    · simp only [Nat.pow_zero,Nat.one_mul]; omega
    · simp only [Nat.pow_zero,Nat.one_mul]; unfold ReverseQ64.Terminal; omega
  rw [show 27*(1243+2048*w)-1=33560+55296*w by omega]
  have f0 := shift_meet ⟨1243,2048⟩ 1 ⟨1865,3072⟩ 0 (by decide +kernel) w
  dsimp only [Prog.at] at f0
  have f1 := ForwardQ64.minus _ g3
  rw [show 3*(1865+3072*w)-1=5594+9216*w by omega] at f1
  have f2 := shift_meet ⟨5594,9216⟩ 0 ⟨3729,6144⟩ 1 (by decide +kernel) w
  dsimp only [Prog.at] at f2
  have f3 := shift_meet ⟨3729,6144⟩ 1 ⟨5594,9216⟩ 0 (by decide +kernel) w
  dsimp only [Prog.at] at f3
  have f4 := (show Converges (5594+9216*w) → Converges (3*(5594+9216*w)-1) from mid w)
  rw [show 3*(5594+9216*w)-1=16781+27648*w by omega] at f4
  have f5 := shift_meet ⟨16781,27648⟩ 0 ⟨11187,18432⟩ 1 (by decide +kernel) w
  dsimp only [Prog.at] at f5
  have f6 := ForwardQ64.minus _ g1
  rw [show 3*(11187+18432*w)-1=33560+55296*w by omega] at f6
  exact fun hx => f6 ( f5 ( f4 ( f3 ( f2 ( f1 ( f0 (hx)))))))

theorem terminal (w : Nat) : Converges (4*(1243+2048*w)) → Converges (3*(4*(1243+2048*w))-1) := by
  rw [show 4*(1243+2048*w)=4972+8192*w by omega,show 3*(4972+8192*w)-1=14915+24576*w by omega]
  have h := triple w
  rw [show 27*(1243+2048*w)-1=33560+55296*w by omega] at h
  have l := shift_meet ⟨4972,8192⟩ 2 ⟨1243,2048⟩ 0 (by decide +kernel) w
  have r := shift_meet ⟨33560,55296⟩ 0 ⟨14915,24576⟩ 2 (by decide +kernel) w
  exact fun hx => r (h (l hx))

theorem evenEnd (w : Nat) : Converges (2*(4*(1243+2048*w))) → Converges (3*(2*(4*(1243+2048*w)))-2) := by
  let q := 4*(1243+2048*w)
  change Converges (2*q) → Converges (3*(2*q)-2)
  have hq : q>0 := by unfold q; omega
  have l := shift_meet ⟨0,2⟩ 1 ⟨0,1⟩ 0 (by decide +kernel) q
  have r := shift_meet ⟨2,3⟩ 0 ⟨4,6⟩ 1 (by decide +kernel) (q-1)
  dsimp [Prog.at] at l r
  simp only [Nat.zero_add,Nat.one_mul] at l
  rw [show 2+3*(q-1)=3*q-1 by omega,show 4+6*(q-1)=3*(2*q)-2 by omega] at r
  exact fun hx => r (terminal w (l hx))

theorem normalize (h m : Nat) (g : Converges (1+3^h*m) → Converges (3*(1+3^h*m)-2)) :
    Converges (1+4^h*m) → Converges (1+3*(4^h*m)) := by
  induction h generalizing m with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at g ⊢
    rw [show 3*(1+m)-2=1+3*m by omega] at g
    exact g
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at g ⊢
    have step := ih (3*m) g
    have l := shift_meet ⟨1,4⟩ 2 ⟨1,3⟩ 0 (by decide +kernel) (4^h*m)
    have r := shift_meet ⟨1,9⟩ 0 ⟨1,12⟩ 2 (by decide +kernel) (4^h*m)
    dsimp [Prog.at] at l r
    rw [show 4^h*(4*m)=4*(4^h*m) by ac_rfl]
    rw [show 3*(4*(4^h*m))=12*(4^h*m) by omega]
    have hn : 4^h*(3*m)=3*(4^h*m) := by ac_rfl
    rw [hn] at step
    rw [show 3*(3*(4^h*m))=9*(4^h*m) by omega] at step
    exact fun a => r (step (l a))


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



def Domain (w h B : Nat) := m w=1+4^h*B ∧ (3^h*B)%16384=9943
def Guard (w : Nat) := ∃ h B, Domain w h B

theorem crt (h : Nat) : ∃ w₀, ∀ s : Nat, ∃ B, Domain (w₀+16384*4^h*s) h B := by
  let D : Nat := 19383245667680019896796723
  obtain ⟨x,b,E⟩ := solve 16334580866182086835901665 D 1 (2*h) (by decide +kernel)
  rw [Nat.pow_mul] at E
  change 16334580866182086835901665+D*x=1+4^h*b at E
  obtain ⟨v,k,K⟩ := solve (3^h*b) (3^h*D) 9943 14 (oddmul (odd3 h) (by decide +kernel))
  change 3^h*b+3^h*D*v=9943+16384*k at K
  refine ⟨x+4^h*v,?_⟩
  intro s
  let j := v+16384*s
  refine ⟨b+D*j,?_,?_⟩
  · rw [show x+4^h*v+16384*4^h*s=x+4^h*j by
          unfold j
          rw [Nat.mul_add (4^h) v,Nat.add_assoc,show 16384*4^h*s=4^h*(16384*s) by ac_rfl]]
    exact line E j
  · have ek : 3^h*(b+D*j)=9943+16384*(k+(3^h*D)*s) := by
      rw [Nat.mul_add,← Nat.mul_assoc (3^h) D j]
      exact line K s
    rw [ek,Nat.add_mul_mod_self_left]

theorem veto {w : Nat} (g : Guard w) : ¬Rest28Shadow34.Guard w := by
  obtain ⟨h,B,e,c⟩ := g
  have hp : (3^h*B)%2=1 := by omega
  rw [Nat.mul_mod,odd3,Nat.one_mul,Nat.mod_mod] at hp
  unfold Rest28Shadow34.Guard
  rw [e,K16Iff.expanded_iff h B hp]
  exact K16Iff.noLift (by omega)

theorem bridge {w : Nat} (g : Guard w) : Converges (m w) → Converges (3*m w-2) := by
  obtain ⟨h,B,e,c⟩ := g
  rw [e,show 3*(1+4^h*B)-2=1+3*(4^h*B) by omega]
  apply normalize
  rw [show 1+3^h*B=2*(4*(1243+2048*((3^h*B)/16384))) by omega]
  exact evenEnd _

def Extra (i : Nat) := ∃ w, Guard w ∧ i=a+ad*w
def Candidate (i : Nat) := K17FirstTwo.Candidate i ∨ Extra i

theorem disjoint {i : Nat} (g : Extra i) : ¬Rest28Shadow34.Extra i := by
  obtain ⟨w,h,rfl⟩ := g
  rintro ⟨v,hv,e⟩
  have eq : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel e)
  exact veto h (eq.symm ▸ hv)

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

private theorem new_extra_phase {i : Nat} (h : Extra i) : i%2048=1021 := by
  obtain ⟨n,_,rfl⟩ := h
  unfold a ad
  omega

def Get (a : Nat) := ∀ j, LiveNow j → ¬Candidate j → NewDown a j → Transfer j

theorem pay {a d w : Nat} {p : Prog}
    (ok : Var167.checkLeaf (1000000000000000000000000000000,1000000000000000000000000000000) p)
    (price : AutoRank.check weights522 ⟨a,d,p.a,p.d⟩ = true)
    (off : p.at w%2048≠167 ∧ p.at w%2048≠1021)
    (gate : AvoidGate p.a p.d) (get : Get (a+d*w)) : Transfer (p.at w) := by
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
  · exact AutoRank.sound weights522 ⟨a,d,p.a,p.d⟩ price w

theorem route (w : Nat) (link : Converges (m w) → Converges (3*m w-2)) (get : Get (a+ad*w)) : Transfer (a+ad*w) := by
  unfold a ad at get ⊢
  have pG : Transfer ((⟨4516947740573549761372019295,5359984957120804898281095168⟩ : Prog).at w) := pay (a:=169003663689370978811499604989) (d:=200546286364231604533658124288) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pH : Transfer ((⟨4578573654552741734949698079,5433112651056743003744894976⟩ : Prog).at w) := pay (a:=169003663689370978811499604989) (d:=200546286364231604533658124288) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pI : Transfer ((⟨24419059490947955919731723091,28976600805635962686639439872⟩ : Prog).at w) := pay (a:=169003663689370978811499604989) (d:=200546286364231604533658124288) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pB : Transfer ((⟨2379297575281540615043697403,2823366561775568012263292928⟩ : Prog).at w) := pay (a:=169003663689370978811499604989) (d:=200546286364231604533658124288) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pC : Transfer ((⟨119099208003404144098676289,141327728361583722903896064⟩ : Prog).at w) := pay (a:=169003663689370978811499604989) (d:=200546286364231604533658124288) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have e0 := shift_meet (xp ⟨169003663689370978811499604989,200546286364231604533658124288⟩) 53 (xp ⟨4516947740573549761372019295,5359984957120804898281095168⟩) 24 (by decide +kernel) w
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨4516947740573549761372019295,5359984957120804898281095168⟩) 19 (xp ⟨4578573654552741734949698079,5433112651056743003744894976⟩) 0 (by decide +kernel) w
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨4578573654552741734949698079,5433112651056743003744894976⟩) 0 (xp ⟨24419059490947955919731723091,28976600805635962686639439872⟩) 4 (by decide +kernel) w
  rw [yp_at,xp_at] at e2
  have HL := shift_meet (yp ⟨24419059490947955919731723091,28976600805635962686639439872⟩) 47 ⟨16334580866182086835901665,19383245667680019896796723⟩ 0 (by decide +kernel) w
  rw [yp_at] at HL
  have HR := shift_meet ⟨49003742598546260507704993,58149737003040059690390169⟩ 0 (xp ⟨2379297575281540615043697403,2823366561775568012263292928⟩) 69 (by decide +kernel) w
  rw [xp_at] at HR
  dsimp [Prog.at] at HL HR
  rw [show 49003742598546260507704993+58149737003040059690390169*w=3*m w-2 by unfold m; omega] at HR
  have e3 := fun hx => HR (link (HL hx))
  have e4 := shift_meet (yp ⟨2379297575281540615043697403,2823366561775568012263292928⟩) 26 (xp ⟨119099208003404144098676289,141327728361583722903896064⟩) 9 (by decide +kernel) w
  rw [yp_at,xp_at] at e4
  have e5 := shift_meet (yp ⟨119099208003404144098676289,141327728361583722903896064⟩) 17 (yp ⟨169003663689370978811499604989,200546286364231604533658124288⟩) 56 (by decide +kernel) w
  rw [yp_at,yp_at] at e5
  exact fun hx => e5 (pC (e4 (pB (e3 (pI (e2 (pH (e1 (pG (e0 hx))))))))))

theorem active_iff : K17FirstTwo.Remaining0 ↔ Rest Candidate := by
  unfold K17FirstTwo.Remaining0
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (.inl h))
  · intro rem i live out
    by_cases h : Extra i
    · obtain ⟨n,g,rfl⟩ := h
      exact route n (bridge g) (fun j lj oj _ => rem j lj oj)
    · exact rem i live (fun e => e.elim out h)

theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬K17FirstTwo.Candidate i ∧ Candidate i) ↔ (LiveNow i ∧ ¬K17FirstTwo.Candidate i ∧ Extra i) := by
  constructor
  · rintro ⟨lv,out,old|new⟩
    · exact (out old).elim
    · exact ⟨lv,out,new⟩
  · rintro ⟨lv,out,new⟩
    exact ⟨lv,out,.inr new⟩

end Rest28Triple
