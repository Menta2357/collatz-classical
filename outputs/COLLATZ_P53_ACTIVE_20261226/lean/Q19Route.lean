import SignaturePort
namespace Q19Route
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

private theorem before {j : Nat} (hf : FlexSafe j)
    (n : ∀ m r, (m,r) ∈ masks → j%m≠r)
    (retain : ¬R107Adaptive.Added135 j)
    (ng : ¬Fusion701Pruned.NeighborGuard j) (direct : ¬Base0Direct27.Direct j)
    (fav : ¬CollatzResidualBase0Rank0A11Favorable.Removed j) : WasPending j := by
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
  refine ⟨live, retain,
    (n 2048 51 (by decide)), (n 2048 1569 (by decide)), ?_⟩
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




open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
set_option maxHeartbeats 800000000
set_option maxRecDepth 32768



open Rest28Shadow34 (a ad m)

open Rest28Triple (Get)

def neq (p : Prog) (n : Nat) : Prop := p.a%Nat.gcd p.d 2048 ≠ n%Nat.gcd p.d 2048
instance (p : Prog) (n : Nat) : Decidable (neq p n) := by unfold neq; infer_instance
theorem notPhase {p : Prog} {n : Nat} (w : Nat) (h : neq p n) : (p.at w)%2048≠n := by
  intro e
  apply P53Three.affineAvoid (t:=w) h
  exact e
def off (p : Prog) : Prop := neq p 73 ∧ neq p 85 ∧ neq p 1107 ∧ neq p 167 ∧ neq p 105 ∧ neq p 273 ∧ neq p 5 ∧ neq p 17 ∧ neq p 1873 ∧ neq p 1793 ∧ neq p 721 ∧ neq p 1855 ∧ neq p 1001 ∧ neq p 149 ∧ neq p 1109 ∧ neq p 1437 ∧ neq p 1309 ∧ neq p 413 ∧ neq p 1465 ∧ neq p 1785
instance (p : Prog) : Decidable (off p) := by unfold off; infer_instance
def checkLeaf (p : Prog) : Prop :=
   AffineFlex p.a p.d ∧
   masks.all (fun z => decide (p.a%Nat.gcd p.d z.1 ≠ z.2%Nat.gcd p.d z.1))=true ∧
   p.a%Nat.gcd p.d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd p.d R107Adaptive.row.d ∧
   off p ∧ clean p=true ∧
   (p.a%Nat.gcd p.d special.2 ≠ special.1%Nat.gcd p.d special.2)
instance (p : Prog) : Decidable (checkLeaf p) := by unfold checkLeaf; infer_instance


theorem port {w : Nat} {p : Prog} (s : checkLeaf p) (netOff : ∀ u t,p.at w≠ Net11.target u t)
    (get : ∀ i, LiveNow i → ¬Joint1001.Candidate i → i=p.at w →
       Transfer i) : Transfer (p.at w) := by
  by_cases ng : Fusion701Pruned.NeighborGuard (p.at w)
  · exact P53Flex.neighborTransfer ng
  by_cases dr : Base0Direct27.Direct (p.at w)
  · exact Base0Direct27.transfer _ dr
  by_cases fv : CollatzResidualBase0Rank0A11Favorable.Removed (p.at w)
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fv
  obtain ⟨hf,hm,hr,hp,hc,hs⟩ := s
  have hn : ∀ m n, (m,n) ∈ masks → (p.at w)%m≠n :=
    fun m n mem => P53Three.affineAvoid (t:=w) (of_decide_eq_true (List.all_eq_true.mp hm (m,n) mem))
  have old : WasPending (p.at w) := before (affineFlex _ _ w hf) hn (retain w hr) ng dr fv
  have ho := no_old (r:=0) (w:=w) (p:=p) ⟨by decide,by decide,by omega⟩ hc (.inl hs)
  obtain ⟨a73,a85,a1107,a167,a105,a273,a5,a17,a1873,a1793,a721,a1855,a1001,a149,_,_,_,_,_,_⟩ := hp
  have s73 := notPhase (p:=p) (n:=73) w a73
  have s85 := notPhase (p:=p) (n:=85) w a85
  have s1107 := notPhase (p:=p) (n:=1107) w a1107
  have s167 := notPhase (p:=p) (n:=167) w a167
  have s105 := notPhase (p:=p) (n:=105) w a105
  have s273 := notPhase (p:=p) (n:=273) w a273
  have s5 := notPhase (p:=p) (n:=5) w a5
  have s17 := notPhase (p:=p) (n:=17) w a17
  have s1873 := notPhase (p:=p) (n:=1873) w a1873
  have s1793 := notPhase (p:=p) (n:=1793) w a1793
  have s721 := notPhase (p:=p) (n:=721) w a721
  have s1855 := notPhase (p:=p) (n:=1855) w a1855
  have s1001 := notPhase (p:=p) (n:=1001) w a1001
  have s149 := notPhase (p:=p) (n:=149) w a149
  refine get _ ?_ ?_ rfl
  all_goals clear hs ng dr fv hn hr hm hf get hc
  all_goals generalize eqi : p.at w = i at *
  · refine ⟨⟨old,?_,?_⟩,?_⟩
    · rintro (e|e|e)
      · exact s73 (by omega)
      · have := Phase1107GuardedCandidate.cut_phase _ e; exact s1107 (by omega)
      · exact not85 s85 e
    · intro e
      have := Phase1107AfterTriple.on1107 e
      exact s1107 (by omega)
    · rintro ⟨y,_,_,he⟩
      unfold NineCRT.origin NineCRT.idx at he
      exact s1107 (by omega)
  · rintro (prev|uv)
    · rcases prev with prev|⟨t,eq⟩
      · rcases prev with prev|⟨t,eq⟩
        · rcases prev with prev|⟨t,eq⟩
          · rcases prev with prev|⟨t,eq⟩
            · rcases prev with prev|⟨t,eq⟩
              · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp prev with prev|⟨t,eq⟩
                · rcases prev with (((prev|net)|⟨t,eq⟩)|⟨t,eq⟩)|⟨t,eq⟩
                  · exact ho prev
                  · obtain ⟨⟨u,t⟩,eq⟩ := net
                    change i=Net11.target u t at eq
                    exact netOff u t eq
                  · apply s273; rw [eq]; unfold Down273.J; omega
                  · apply s105; rw [eq]; unfold Down273.A; omega
                  · apply s5; rw [eq]; unfold Blind2.O; omega
                · apply s17; rw [eq]; omega
              · apply s17; rw [eq]; unfold Full2065.a; omega
            · apply s1873; rw [eq]; unfold Full2065.c; omega
          · apply s1793; rw [eq]; unfold No1873.k; omega
        · apply s721; rw [eq]; unfold No1793.p; omega
      · apply s1855; rw [eq]; unfold No1793.q; omega
    · rcases uv with ⟨t,eq⟩|⟨t,eq⟩
      · apply s1001; rw [eq]; unfold No1855.u; omega
      · apply s149; rw [eq]; unfold No1855.v; omega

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

theorem payExact {a w : Nat} {p : Prog}
    (ok : checkLeaf p) (netOff : ∀ u t,p.at w ≠ Net11.target u t)
    (price : NewDown a (p.at w))
    (off : p.at w%2048≠167 ∧ p.at w%2048≠1021)
    (gate : AvoidGate p.a p.d) (get : Get a) : Transfer (p.at w) := by
  apply port ok netOff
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


def w (v : Nat) := 19+2^37*v
def org (v : Nat) := Rest28Shadow34.a+ad*w v
def entry : Prog := ⟨384616248552102464875039402,2664012999456619828779879054239072256⟩
def goal : Prog := ⟨3*entry.a-2,3*entry.d⟩
def firstP : Prog := ⟨64102708092017077479173233,444002166576103304796646509039845376⟩
def mid : Prog := ⟨21052638172771465007639720955,2278427766322737244219685078890586112*64⟩
def lastP : Prog := ⟨1248972430660025878138782273,135170397269635046471040887248635846*64⟩
def lower : Prog := ⟨5263159543192866251909930239,569606941580684311054921269722646528*64⟩
def upper : Prog := ⟨27*lower.a-1,27*lower.d⟩
def q : Prog := ⟨18713456153574635562346418627,129617224039693496560053195599108898816⟩
def nine : Prog := ⟨9*q.a+2,9*q.d⟩

theorem apart (v : Nat) (u : Net11.Port) (t : Nat) : mid.at v ≠ Net11.target u t := by
  cases u <;> dsimp [mid,Prog.at,Net11.target] <;> omega
def A := Rest28Shadow34.a+ad*19
def D := ad*2^37
theorem price {p : Prog} (ok : AutoRank.check weights522 ⟨A,D,p.a,p.d⟩=true) (v : Nat) :
    NewDown (org v) (p.at v) := by
  rw [show org v=A+D*v by unfold org w A D Rest28Shadow34.a ad; omega]
  exact AutoRank.sound weights522 ⟨A,D,p.a,p.d⟩ ok v

theorem paid (v : Nat) (get : Get (org v)) :
    Transfer (firstP.at v) ∧ Transfer (mid.at v) ∧ Transfer (lastP.at v) := by
  refine ⟨?_,?_,?_⟩
  · exact ShadowHeights.pay (p:=firstP) (w:=v) (by decide +kernel) 
      (price (p:=firstP) (by decide +kernel) v) (by dsimp [firstP,Prog.at];omega) (by decide +kernel) get
  · exact payExact (p:=mid) (w:=v) (by decide +kernel) (apart v)
      (price (p:=mid) (by decide +kernel) v) (by dsimp [mid,Prog.at];omega) (by decide +kernel) get
  · exact ShadowHeights.pay (p:=lastP) (w:=v) (by decide +kernel) 
      (price (p:=lastP) (by decide +kernel) v) (by dsimp [lastP,Prog.at];omega) (by decide +kernel) get

theorem link (v : Nat) (get : Get (org v)) :
    Converges (m (w v)) → Converges (3*m (w v)-2) := by
  have e1 := shift_meet entry 1 (xp firstP) 0 (by decide +kernel) v
  have e2 := shift_meet (yp firstP) 14 nine 0 (by decide +kernel) v
  have e3 := shift_meet nine 5 upper 0 (by decide +kernel) v
  have e4 := shift_meet upper 0 (xp mid) 2 (by decide +kernel) v
  have e5 := shift_meet (yp mid) 12 (xp lastP) 0 (by decide +kernel) v
  have e6 := shift_meet (yp lastP) 0 lower 10 (by decide +kernel) v
  have e7 := shift_meet lower 0 q 5 (by decide +kernel) v
  have e8 := shift_meet q 0 goal 15 (by decide +kernel) v
  rw [xp_at] at e1 e4
  rw [yp_at] at e2 e6
  rw [yp_at,xp_at] at e5
  rw [show m (w v)=entry.at v by dsimp [m,w,entry,Prog.at];omega,
      show 3*entry.at v-2=goal.at v by dsimp [entry,goal,Prog.at];omega]
  obtain ⟨p1,p2,p3⟩ := paid v get
  exact fun h => e8 (e7 (e6 (p3 (e5 (p2 (e4 (e3 (e2 (p1 (e1 h))))))))))

theorem transfer (v : Nat) (get : Get (org v)) : Transfer (org v) :=
  Rest28Triple.route (w v) (link v get) get

theorem result (v : Nat) : LiveNow (org v) ∧ ¬K17FirstTwo.Candidate (org v) ∧
    (Get (org v) → Transfer (org v)) :=
  ⟨(Rest28Mixed.fresh (w v)).1,(Rest28Mixed.fresh (w v)).2,transfer v⟩
end Q19Route
