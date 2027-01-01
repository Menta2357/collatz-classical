import Q19Mask
namespace Q19Exact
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
def off (p : Prog) : Prop := neq p 73 ∧ neq p 85 ∧ neq p 1107 ∧ neq p 167 ∧ neq p 1793 ∧ neq p 149
instance (p : Prog) : Decidable (off p) := by unfold off; infer_instance
def checkLeaf (p : Prog) : Prop :=
   AffineFlex p.a p.d ∧
   masks.all (fun z => decide (p.a%Nat.gcd p.d z.1 ≠ z.2%Nat.gcd p.d z.1))=true ∧
   p.a%Nat.gcd p.d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd p.d R107Adaptive.row.d ∧
   off p ∧ clean p=true ∧
   (p.a%Nat.gcd p.d special.2 ≠ special.1%Nat.gcd p.d special.2)
instance (p : Prog) : Decidable (checkLeaf p) := by unfold checkLeaf; infer_instance


def rows : List (Nat × Nat) := [(342289, 463856467968), (105, 143327232), (2053, 463856467968), (2065, 1020031160299843366158336), (2065, 463856467968), (3921, 880602513408), (21201, 4760622968832), (22335, 5015306502144), (23529, 5283615080448), (113749, 196608), (15445, 196608), (198045, 221184), (187677, 221184), (170397, 221184), (133533, 221184), (40221, 221184), (15801, 221184), (14073, 221184), (17403, 294912), (52219, 1769472)]

def separate (p : Prog) := rows.all (fun z => decide (p.a%Nat.gcd p.d z.2 ≠ z.1%Nat.gcd p.d z.2)) = true
instance (p : Prog) : Decidable (separate p) := by unfold separate; infer_instance

theorem avoids {p : Prog} (h : separate p) (w : Nat) (x y t : Nat) (mem : (x,y) ∈ rows) :
    p.at w ≠ x+y*t := by
  have bad : p.a%Nat.gcd p.d y ≠ x%Nat.gcd p.d y :=
    of_decide_eq_true (List.all_eq_true.mp h (x,y) mem)
  intro eq
  apply bad
  have h1 := congrArg (fun z : Nat => z%Nat.gcd p.d y) eq
  change (p.a+p.d*w)%Nat.gcd p.d y = (x+y*t)%Nat.gcd p.d y at h1
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_left p.d y) (Nat.dvd_mul_right p.d w)),
      Nat.add_zero, Nat.mod_mod, Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_right p.d y) (Nat.dvd_mul_right y t)),
      Nat.add_zero, Nat.mod_mod] at h1
  exact h1

theorem port {w : Nat} {p : Prog} (s : checkLeaf p) (sep : separate p)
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
  obtain ⟨a73,a85,a1107,_,a1793,a149⟩ := hp
  have avoidRow := avoids sep w
  have s73 := notPhase (p:=p) (n:=73) w a73
  have s85 := notPhase (p:=p) (n:=85) w a85
  have s1107 := notPhase (p:=p) (n:=1107) w a1107
  have s1793 := notPhase (p:=p) (n:=1793) w a1793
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
                    cases u
                    · exact avoidRow 113749 196608 t (by decide) eq
                    · exact avoidRow 15445 196608 t (by decide) eq
                    · exact avoidRow 198045 221184 t (by decide) eq
                    · exact avoidRow 187677 221184 t (by decide) eq
                    · exact avoidRow 170397 221184 t (by decide) eq
                    · exact avoidRow 133533 221184 t (by decide) eq
                    · exact avoidRow 40221 221184 t (by decide) eq
                    · exact avoidRow 15801 221184 t (by decide) eq
                    · exact avoidRow 14073 221184 t (by decide) eq
                    · exact avoidRow 17403 294912 t (by decide) eq
                    · exact avoidRow 52219 1769472 t (by decide) eq
                  · exact avoidRow 342289 463856467968 t (by decide) eq
                  · exact avoidRow 105 143327232 t (by decide) eq
                  · exact avoidRow 2053 463856467968 t (by decide) eq
                · exact avoidRow 2065 1020031160299843366158336 t (by decide) eq
              · exact avoidRow 2065 463856467968 t (by decide) eq
            · exact avoidRow 3921 880602513408 t (by decide) eq
          · apply s1793; rw [eq]; unfold No1873.k; omega
        · exact avoidRow 21201 4760622968832 t (by decide) eq
      · exact avoidRow 22335 5015306502144 t (by decide) eq
    · rcases uv with ⟨t,eq⟩|⟨t,eq⟩
      · exact avoidRow 23529 5283615080448 t (by decide) eq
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
    (ok : checkLeaf p) (sep : separate p)
    (price : NewDown a (p.at w))
    (off : p.at w%2048≠167 ∧ p.at w%2048≠1021)
    (gate : AvoidGate p.a p.d) (get : Get a) : Transfer (p.at w) := by
  apply port ok sep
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



open Q19Mask (row A D org w firstP mid lastP)
def extra : List Nat := [24,28,53,54,56]
def classes := Q19Mask.classes ++ extra
def Good (c : Nat) : Prop :=
  (checkLeaf (Q19Mask.row c) ∧ separate (Q19Mask.row c)) ∧ Var167.neq (Q19Mask.row c) 167 ∧ Var167.neq (Q19Mask.row c) 1021 ∧ AvoidGate (Q19Mask.row c).a (Q19Mask.row c).d ∧
  AutoRank.check weights522 ⟨Q19Mask.A+Q19Mask.D*c,Q19Mask.D*64,(Q19Mask.row c).a,(Q19Mask.row c).d⟩ = true
instance (c : Nat) : Decidable (Good c) := by unfold Good; infer_instance

theorem table : extra.all (fun c => decide (Good c)) = true := by decide +kernel

theorem paid (c v : Nat) (hc : c ∈ extra) (get : Get (Q19Mask.org (c+64*v))) :
    Transfer (Q19Mask.firstP.at (c+64*v)) ∧ Transfer (Q19Mask.mid.at (c+64*v)) ∧ Transfer (Q19Mask.lastP.at (c+64*v)) := by
  refine ⟨?_,?_,?_⟩
  · exact ShadowHeights.pay (p:=Q19Mask.firstP) (w:=c+64*v) (by decide +kernel)
      (Q19Mask.price (p:=Q19Mask.firstP) (by decide +kernel) _) (by dsimp [Q19Mask.firstP,Prog.at];omega) (by decide +kernel) get
  · exact Q19Route.payExact (p:=Q19Mask.mid) (w:=c+64*v) (by decide +kernel) (Q19Mask.apart _)
      (Q19Mask.price (p:=Q19Mask.mid) (by decide +kernel) _) (by dsimp [Q19Mask.mid,Prog.at];omega) (by decide +kernel) get
  · have g : Good c := of_decide_eq_true (List.all_eq_true.mp table c hc)
    have pr : NewDown (Q19Mask.org (c+64*v)) ((Q19Mask.row c).at v) := by
      rw [show Q19Mask.org (c+64*v)=Q19Mask.A+Q19Mask.D*c+Q19Mask.D*64*v by unfold Q19Mask.org Q19Mask.w Q19Mask.A Q19Mask.D Rest28Shadow34.a ad; omega]
      exact AutoRank.sound weights522 ⟨Q19Mask.A+Q19Mask.D*c,Q19Mask.D*64,(Q19Mask.row c).a,(Q19Mask.row c).d⟩ g.2.2.2.2 v
    rw [show Q19Mask.lastP.at (c+64*v)=(Q19Mask.row c).at v by dsimp [Q19Mask.row,Prog.at,Q19Mask.lastP];omega]
    exact payExact g.1.1 g.1.2 pr ⟨Var167.notPhase v g.2.1, Var167.notPhase v g.2.2.1⟩ g.2.2.2.1 get


theorem transfer (c v : Nat) (hc : c ∈ classes) (get : Get (Q19Mask.org (c+64*v))) :
    Transfer (Q19Mask.org (c+64*v)) := by
  rcases List.mem_append.mp hc with old|new
  · exact Q19Mask.transfer c v old get
  · exact Rest28Triple.route _ (Q19Mask.link _ (paid c v new get)) get

theorem result (u : Nat) (hu : u%64 ∈ classes) :
    LiveNow (Q19Mask.org u) ∧ ¬K17FirstTwo.Candidate (Q19Mask.org u) ∧ (Get (Q19Mask.org u) → Transfer (Q19Mask.org u)) := by
  refine ⟨(Rest28Mixed.fresh (Q19Mask.w u)).1,(Rest28Mixed.fresh (Q19Mask.w u)).2,?_⟩
  simpa only [Nat.mod_add_div] using transfer (u%64) (u/64) hu

theorem count : classes.Nodup ∧ classes.length=20 ∧ classes.all (· < 64) = true := by
  decide +kernel
end Q19Exact
