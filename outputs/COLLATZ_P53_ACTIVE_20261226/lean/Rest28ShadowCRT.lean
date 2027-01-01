import K17T641
import K17FirstTwo
namespace Rest28ShadowCRT
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
set_option maxHeartbeats 0
set_option maxRecDepth 32768


def a : Nat := 8632111167165140360597807181535465223580669
def ad : Nat := 56448761283780639827012286877641165062012928
def Extra (i : Nat) := ∃ w, i=a+ad*w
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
  obtain ⟨n,rfl⟩ := h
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

theorem route (w : Nat) (get : Get (a+ad*w)) : Transfer (a+ad*w) := by
  unfold a ad at get ⊢
  have pG : Transfer ((⟨230709762035522708066114037580386749831775,1508701640975045057531996429459365935710208⟩ : Prog).at w) := pay (a:=8632111167165140360597807181535465223580669) (d:=56448761283780639827012286877641165062012928) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pH : Transfer ((⟨233857396404114195818641109935299519953439,1529285256922567215766642979561452660064256⟩ : Prog).at w) := pay (a:=8632111167165140360597807181535465223580669) (d:=56448761283780639827012286877641165062012928) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pI : Transfer ((⟨1247239447488609044366085919654930773085011,8156188036920358484088762557661080853676032⟩ : Prog).at w) := pay (a:=8632111167165140360597807181535465223580669) (d:=56448761283780639827012286877641165062012928) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pB : Transfer ((⟨121526129796489327705607394281026765343483,794707037221422910963356143912752427040768⟩ : Prog).at w) := pay (a:=8632111167165140360597807181535465223580669) (d:=56448761283780639827012286877641165062012928) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pC : Transfer ((⟨6083167553671008904086991225264103755329,39780219049146695852894437104885625257984⟩ : Prog).at w) := pay (a:=8632111167165140360597807181535465223580669) (d:=56448761283780639827012286877641165062012928) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have e0 := shift_meet (xp ⟨8632111167165140360597807181535465223580669,56448761283780639827012286877641165062012928⟩) 53 (xp ⟨230709762035522708066114037580386749831775,1508701640975045057531996429459365935710208⟩) 24 (by decide +kernel) w
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨230709762035522708066114037580386749831775,1508701640975045057531996429459365935710208⟩) 19 (xp ⟨233857396404114195818641109935299519953439,1529285256922567215766642979561452660064256⟩) 0 (by decide +kernel) w
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨233857396404114195818641109935299519953439,1529285256922567215766642979561452660064256⟩) 0 (xp ⟨1247239447488609044366085919654930773085011,8156188036920358484088762557661080853676032⟩) 4 (by decide +kernel) w
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨1247239447488609044366085919654930773085011,8156188036920358484088762557661080853676032⟩) 95 (xp ⟨121526129796489327705607394281026765343483,794707037221422910963356143912752427040768⟩) 117 (by decide +kernel) w
  rw [yp_at,xp_at] at e3
  have e4 := shift_meet (yp ⟨121526129796489327705607394281026765343483,794707037221422910963356143912752427040768⟩) 26 (xp ⟨6083167553671008904086991225264103755329,39780219049146695852894437104885625257984⟩) 9 (by decide +kernel) w
  rw [yp_at,xp_at] at e4
  have e5 := shift_meet (yp ⟨6083167553671008904086991225264103755329,39780219049146695852894437104885625257984⟩) 17 (yp ⟨8632111167165140360597807181535465223580669,56448761283780639827012286877641165062012928⟩) 56 (by decide +kernel) w
  rw [yp_at,yp_at] at e5
  exact fun hx => e5 (pC (e4 (pB (e3 (pI (e2 (pH (e1 (pG (e0 hx))))))))))

theorem active_iff : K17FirstTwo.Remaining0 ↔ Rest Candidate := by
  unfold K17FirstTwo.Remaining0
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (.inl h))
  · intro rem i live out
    by_cases h : Extra i
    · obtain ⟨n,rfl⟩ := h
      exact route n (fun j lj oj _ => rem j lj oj)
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
end Rest28ShadowCRT
