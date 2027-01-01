import K17T641
import ReverseAdaptiveQ64
import K17FirstTwo
namespace Rest28Shadow39
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
set_option maxHeartbeats 0
set_option maxRecDepth 32768


def a : Nat := 4179929390974003069484662090749
def ad : Nat := 6417481163655411345077059977216
def m (w : Nat) : Nat := 113624857749313823842078910+174449211009120179071170507*w
def Guard (w : Nat) : Prop := ReverseAdaptiveQ64.Guard (m w)
def Extra (i : Nat) := ∃ w, Guard w ∧ i=a+ad*w
def Candidate (i : Nat) := K17FirstTwo.Candidate i ∨ Extra i
private theorem delta_not167 (i : Nat) (h : Delta i) : i%2048 ≠ 167 := by
  rcases h with (v7|six|nine)|j22
  · have := PortV7TerminalWideUnion.candidatePhase i v7
    omega
  · obtain ⟨p,t,rfl⟩ := six
    cases p <;> simp only [SixGate.origin] <;> omega
  · obtain ⟨p,t,rfl⟩ := nine
    cases p <;> simp only [RankGate.origin] <;> omega
  · rcases j22 with ((⟨t,_,rfl⟩|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩)|⟨t,_,rfl⟩
    all_goals simp only [JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3,
      JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54,
      JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118,
      JointGate92V7Last22Guard.edge22]
    all_goals omega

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

theorem route (w : Nat) (g : Guard w) (get : Get (a+ad*w)) : Transfer (a+ad*w) := by
  unfold a ad at get ⊢
  have pG : Transfer ((⟨111716646882989647726993922655,171519518627865756744995045376⟩ : Prog).at w) := pay (a:=4179929390974003069484662090749) (d:=6417481163655411345077059977216) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pH : Transfer ((⟨113240826675687601809847597599,173859604833815776119836639232⟩ : Prog).at w) := pay (a:=4179929390974003069484662090749) (d:=6417481163655411345077059977216) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pI : Transfer ((⟨603951075603667209652520520531,927251225780350805972462075904⟩ : Prog).at w) := pay (a:=4179929390974003069484662090749) (d:=6417481163655411345077059977216) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pB : Transfer ((⟨58846628810792900860309555963,90347729976818176392425373696⟩ : Prog).at w) := pay (a:=4179929390974003069484662090749) (d:=6417481163655411345077059977216) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pC : Transfer ((⟨2945653775235078602176597569,4522487307570679132924674048⟩ : Prog).at w) := pay (a:=4179929390974003069484662090749) (d:=6417481163655411345077059977216) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have e0 := shift_meet (xp ⟨4179929390974003069484662090749,6417481163655411345077059977216⟩) 53 (xp ⟨111716646882989647726993922655,171519518627865756744995045376⟩) 24 (by decide +kernel) w
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨111716646882989647726993922655,171519518627865756744995045376⟩) 19 (xp ⟨113240826675687601809847597599,173859604833815776119836639232⟩) 0 (by decide +kernel) w
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨113240826675687601809847597599,173859604833815776119836639232⟩) 0 (xp ⟨603951075603667209652520520531,927251225780350805972462075904⟩) 4 (by decide +kernel) w
  rw [yp_at,xp_at] at e2
  have HL := shift_meet (yp ⟨603951075603667209652520520531,927251225780350805972462075904⟩) 52 ⟨340874573247941471526236732,523347633027360537213511521⟩ 0 (by decide +kernel) w
  rw [yp_at] at HL
  have HR := shift_meet ⟨113624857749313823842078910,174449211009120179071170507⟩ 0 (xp ⟨58846628810792900860309555963,90347729976818176392425373696⟩) 74 (by decide +kernel) w
  rw [xp_at] at HR
  dsimp [Prog.at] at HL HR
  rw [show 340874573247941471526236732+523347633027360537213511521*w=3*m w+2 by unfold m; omega] at HL
  have e3 := fun hx => HR (ReverseAdaptiveQ64.reverse (m w) g (HL hx))
  have e4 := shift_meet (yp ⟨58846628810792900860309555963,90347729976818176392425373696⟩) 26 (xp ⟨2945653775235078602176597569,4522487307570679132924674048⟩) 9 (by decide +kernel) w
  rw [yp_at,xp_at] at e4
  have e5 := shift_meet (yp ⟨2945653775235078602176597569,4522487307570679132924674048⟩) 17 (yp ⟨4179929390974003069484662090749,6417481163655411345077059977216⟩) 56 (by decide +kernel) w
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
      exact route n g (fun j lj oj _ => rem j lj oj)
    · exact rem i live (fun e => e.elim out h)

theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬K17FirstTwo.Candidate i ∧ Candidate i) ↔ (LiveNow i ∧ ¬K17FirstTwo.Candidate i ∧ Extra i) := by
  constructor
  · rintro ⟨lv,out,old|new⟩
    · exact (out old).elim
    · exact ⟨lv,out,new⟩
  · rintro ⟨lv,out,new⟩
    exact ⟨lv,out,.inr new⟩
#print axioms route
#print axioms active_iff
#print axioms exact_delta
end Rest28Shadow39
