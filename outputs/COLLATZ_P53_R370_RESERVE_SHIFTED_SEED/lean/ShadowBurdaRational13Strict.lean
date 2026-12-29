import ShadowBurdaRational13Phase127Wall
namespace ShadowBurdaRational13Strict
open Mask167
open RankedUnion
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 800000000
set_option maxRecDepth 16384


open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
open Rest28Triple (Get)
open Rest28Shadow34 (a ad m)
open P53Balance (newRank)
open ShadowBurdaRational13Historical1107 (checkLeaf separate port)
def StrictGet (i : Nat) : Prop :=
  ∀ j, LiveNow j → ¬Rest28Triple.Candidate j → newRank j<newRank i → Transfer j
theorem oldGet (i : Nat) (get : StrictGet i) : Get i := by
  intro j lj oj down
  apply get j lj oj
  unfold NewDown at down
  omega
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

theorem payStrict {a w : Nat} {p : Prog}
    (ok : checkLeaf p) (sep : separate p)
    (price : newRank (p.at w)<newRank a)
    (off : p.at w%2048≠167 ∧ p.at w%2048≠1021)
    (gate : AvoidGate p.a p.d) (get : StrictGet a)
    (nGuard : ¬Phase1107GuardedCandidate.Cut (p.at w))
    (nAdaptive : ¬Phase1107AdaptiveNet.Cut (p.at w))
    (nNine : ¬NineCRT.Cut (p.at w)) : Transfer (p.at w) := by
  apply port ok sep nGuard nAdaptive nNine
  rintro i live old rfl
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





theorem payNormal {a w : Nat} {p : Prog}
    (ok : checkLeaf p) (sep : separate p)
    (price : newRank (p.at w)<newRank a)
    (off : p.at w%2048≠167 ∧ p.at w%2048≠1021)
    (gate : AvoidGate p.a p.d) (get : StrictGet a)
    (no1107 : p.at w%2048≠1107) : Transfer (p.at w) := by
  apply payStrict ok sep price off gate get
  · intro h
    exact no1107 (Phase1107GuardedCandidate.cut_phase _ h)
  · intro h
    exact no1107 (Phase1107AfterTriple.on1107 h)
  · rintro ⟨v,_,_,e⟩
    apply no1107
    rw [e]
    unfold NineCRT.origin NineCRT.idx
    omega
theorem priceMax (p : Prog) (t a l : Nat)
    (maximal : 2*(3268581+42467328*l)+1<newRank a)
    (bound : p.at t≤3268581+42467328*l)
    (wt : AutoRank.high weights522 p.a p.d=1) : newRank (p.at t)<newRank a := by
  have H := AutoRank.upper weights522 p.a p.d t
  rw [wt] at H
  have hi := Nat.mul_le_mul_right (2*p.at t+1) H
  rw [Nat.one_mul] at hi
  change newRank (p.at t)≤2*p.at t+1 at hi
  omega
theorem allEight (a l : Nat) (L3 : l%3=2) (maximal : 2*(3268581+42467328*l)+1<newRank a)
    (get : StrictGet a) : Transfer (472+6144*l) := by
  let k := l/3
  have E : l=2+3*k := by unfold k; omega
  have p0 : Transfer (945+12288*l) := by
    let P : Prog := ⟨25521,36864⟩
    rw [show 945+12288*l=P.at k by simp only [P,Prog.at]; omega]
    apply payNormal (p:=P) (w:=k) (by decide +kernel) (by decide +kernel)
      _ (by simp only [P,Prog.at]; omega) (by decide +kernel) get (by simp only [P,Prog.at]; omega)
    exact priceMax P k a l maximal (by simp only [P,Prog.at]; omega) (by decide +kernel)
  have p1 : Transfer (3268581+42467328*l) := by
    let P : Prog := ⟨88203237,127401984⟩
    rw [show 3268581+42467328*l=P.at k by simp only [P,Prog.at]; omega]
    apply payNormal (p:=P) (w:=k) (by decide +kernel) (by decide +kernel)
      _ (by simp only [P,Prog.at]; omega) (by decide +kernel) get (by simp only [P,Prog.at]; omega)
    exact priceMax P k a l maximal (by simp only [P,Prog.at]; omega) (by decide +kernel)
  have p2 : Transfer (408571+5308416*l) := by
    let P : Prog := ⟨11025403,15925248⟩
    rw [show 408571+5308416*l=P.at k by simp only [P,Prog.at]; omega]
    apply payNormal (p:=P) (w:=k) (by decide +kernel) (by decide +kernel)
      _ (by simp only [P,Prog.at]; omega) (by decide +kernel) get (by simp only [P,Prog.at]; omega)
    exact priceMax P k a l maximal (by simp only [P,Prog.at]; omega) (by decide +kernel)
  have p3 : Transfer (363165+4718592*l) := by
    let P : Prog := ⟨9800349,14155776⟩
    rw [show 363165+4718592*l=P.at k by simp only [P,Prog.at]; omega]
    apply payNormal (p:=P) (w:=k) (by decide +kernel) (by decide +kernel)
      _ (by simp only [P,Prog.at]; omega) (by decide +kernel) get (by simp only [P,Prog.at]; omega)
    exact priceMax P k a l maximal (by simp only [P,Prog.at]; omega) (by decide +kernel)
  have p4 : Transfer (484219+6291456*l) := by
    let P : Prog := ⟨13067131,18874368⟩
    rw [show 484219+6291456*l=P.at k by simp only [P,Prog.at]; omega]
    apply payNormal (p:=P) (w:=k) (by decide +kernel) (by decide +kernel)
      _ (by simp only [P,Prog.at]; omega) (by decide +kernel) get (by simp only [P,Prog.at]; omega)
    exact priceMax P k a l maximal (by simp only [P,Prog.at]; omega) (by decide +kernel)
  have b5 : Transfer (121053+1572864*l) := by
    let P : Prog := ⟨3266781,4718592⟩
    rw [show 121053+1572864*l=P.at k by simp only [P,Prog.at]; omega]
    apply payNormal (p:=P) (w:=k) (by decide +kernel) (by decide +kernel)
      _ (by simp only [P,Prog.at]; omega) (by decide +kernel) get (by simp only [P,Prog.at]; omega)
    exact priceMax P k a l maximal (by simp only [P,Prog.at]; omega) (by decide +kernel)
  have p6 : Transfer (484185+6291456*l) := by
    let P : Prog := ⟨13067097,18874368⟩
    rw [show 484185+6291456*l=P.at k by simp only [P,Prog.at]; omega]
    apply payNormal (p:=P) (w:=k) (by decide +kernel) (by decide +kernel)
      _ (by simp only [P,Prog.at]; omega) (by decide +kernel) get (by simp only [P,Prog.at]; omega)
    exact priceMax P k a l maximal (by simp only [P,Prog.at]; omega) (by decide +kernel)
  have p7 : Transfer (11347+147456*l) := by
    let P : Prog := ⟨306259,442368⟩
    rw [show 11347+147456*l=P.at k by simp only [P,Prog.at]; omega]
    apply payStrict (p:=P) (w:=k) (by decide +kernel) (by decide +kernel)
      _ (by simp only [P,Prog.at]; omega) (by decide +kernel) get
      (ShadowBurdaRational13Historical1107.guardOff k)
      (ShadowBurdaRational13Historical1107.adaptiveOff k)
      (ShadowBurdaRational13Historical1107.nineOff k)
    exact priceMax P k a l maximal (by simp only [P,Prog.at]; omega) (by decide +kernel)

  have p5 : Transfer (242107+3145728*l) := by
    rw [show 242107+3145728*l=Base0A11443.a (118+1536*l) by unfold Base0A11443.a; omega]
    apply Base0A11443.transferViaB
    rw [show Base0A11443.b (118+1536*l)=121053+1572864*l by unfold Base0A11443.b; omega]
    exact b5
  rw [show 472+6144*l=88+96*(4+64*l) by omega]
  apply ShadowBurdaRational13HistoricalV4.eight (4+64*l)
  · rw [show 177+192*(4+64*l)=945+12288*l by omega]; exact p0
  · rw [show 614373+663552*(4+64*l)=3268581+42467328*l by omega]; exact p1
  · rw [show 76795+82944*(4+64*l)=408571+5308416*l by omega]; exact p2
  · rw [show 68253+73728*(4+64*l)=363165+4718592*l by omega]; exact p3
  · rw [show 91003+98304*(4+64*l)=484219+6291456*l by omega]; exact p4
  · rw [show 45499+49152*(4+64*l)=242107+3145728*l by omega]; exact p5
  · rw [show 90969+98304*(4+64*l)=484185+6291456*l by omega]; exact p6
  · rw [show 2131+2304*(4+64*l)=11347+147456*l by omega]; exact p7



open ShadowBurdaRational13
def row127 : Row := ⟨127,⟨18559,65536⟩,⟨16723,59049⟩,16⟩
theorem row127_mem : row127∈entries := by simp [row127,entries]

theorem paid127 (t u w : Nat) (E : 13*(16723+59049*t)=4+16^8*u)
    (R : 13*w=4+3^8*u) (get : StrictGet (18559+65536*t)) :
    Transfer (18559+65536*t) := by
  have E' : 13*row127.base.at t=4+16^8*u := E
  obtain ⟨l,L3,W,pay⟩ := ShadowBurdaRational13Low.lower row127 row127_mem t 8 u w (by decide) E' R
  apply pay
  have wall := ShadowBurdaRational13Phase127Wall.wall t u w l E R W
  have exactLeaf := ShadowBurdaRational13Phase127Wall.leafExact l
  have H : 2*(3268581+42467328*l)+1<newRank (18559+65536*t) := by omega
  exact allEight _ l L3 H get

end ShadowBurdaRational13Strict
