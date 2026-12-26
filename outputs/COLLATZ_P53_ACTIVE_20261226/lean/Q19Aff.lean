import Q19Exact
namespace Q19Aff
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


open JointGate92V7Last22Guard (AvoidGate gateRows)
open Rest28Triple (Get)
open Rest28Shadow34 (ad)
open Q19Exact (off separate checkLeaf)
def point (p : Prog) (v : Nat) : Prog := ⟨p.at v,0⟩
theorem inheritMod {p : Prog} {x y : Nat} (v : Nat)
    (h : p.a%Nat.gcd p.d y ≠ x%Nat.gcd p.d y) :
    (point p v).a%Nat.gcd (point p v).d y ≠ x%Nat.gcd (point p v).d y := by
  dsimp [point,Prog.at]
  rw [Nat.gcd_zero_left]
  intro eq
  have he := congrArg (fun z : Nat => z%Nat.gcd p.d y) eq
  dsimp only at he
  rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right p.d y),Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right p.d y),
      Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_left p.d y) (Nat.dvd_mul_right p.d v)),
      Nat.add_zero, Nat.mod_mod] at he
  exact h he

def Fixed (p : Prog) : Prop :=

   masks.all (fun z => decide (p.a%Nat.gcd p.d z.1 ≠ z.2%Nat.gcd p.d z.1))=true ∧
   p.a%Nat.gcd p.d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd p.d R107Adaptive.row.d ∧
   off p ∧ clean p=true ∧
   (p.a%Nat.gcd p.d special.2 ≠ special.1%Nat.gcd p.d special.2)
instance (p : Prog) : Decidable (Fixed p) := by unfold Fixed; infer_instance



theorem inheritLeaf {p : Prog} (v : Nat) (f : Fixed p) (e : separate p) (g : AvoidGate p.a p.d)
    (hf : AffineFlex (p.at v) 0) : checkLeaf (point p v) ∧ separate (point p v) ∧
    AvoidGate (point p v).a (point p v).d := by
  obtain ⟨hm,hr,⟨a1,a2,a3,a4,a5,a6⟩,hc,hs⟩ := f
  refine ⟨⟨hf,?_,inheritMod v hr,⟨inheritMod v a1,inheritMod v a2,inheritMod v a3,
    inheritMod v a4,inheritMod v a5,inheritMod v a6⟩,?_,inheritMod v hs⟩,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro z hz
    exact decide_eq_true (inheritMod v (of_decide_eq_true (List.all_eq_true.mp hm z hz)))
  · apply List.all_eq_true.mpr
    intro z hz
    apply decide_eq_true
    exact Or.imp (inheritMod v) id (of_decide_eq_true (List.all_eq_true.mp hc z hz))
  · apply List.all_eq_true.mpr
    intro z hz
    exact decide_eq_true (inheritMod v (of_decide_eq_true (List.all_eq_true.mp e z hz)))
  · apply List.all_eq_true.mpr
    intro z hz
    exact decide_eq_true (inheritMod v (of_decide_eq_true (List.all_eq_true.mp g z hz)))

open RebaseJointLast22GuardNo1873 (Delta)
open Rest28Shadow34 (a)
private theorem outsideDelta (b d t : Nat) (hg : AvoidGate b d)
    (ph : (b+d*t)%27≠24) : ¬Delta (b+d*t) := by
  have no (x y v : Nat) (mem : (x,y) ∈ gateRows) (hxy : x<y) (eq : b+d*t=x+y*v) : False := by
    apply P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hg (x,y) mem))
    rw [eq]
    rw [Nat.add_mod x (y*v) y, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hxy
  rintro ((v7|six|nine)|recent)
  · apply ph
    rcases v7 with ((h|⟨t,e⟩|⟨t,e⟩|⟨t,e⟩)|⟨r,m,u,_,e⟩)
    · rcases h with (((⟨t,e⟩|⟨t,e⟩)|⟨t,_,e⟩)|⟨t,e⟩)
      all_goals rw [e]; simp only [Port1021HoldoutV7Down273.a0,Port1021HoldoutV7Down273.a1,
        PortV7J5Down273.a0,PortV7J1OddBlind2.a0]; omega
    all_goals rw [e]; simp only [PortV7TerminalBlind2.a0,PortV7TerminalBlind2.a1,PortV7TerminalBlind2.a2,
      PortV7WideMainChecks.AA]; omega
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

private theorem new_extra_phase {i : Nat} (h : Rest28Triple.Extra i) : i%27=24 := by
  obtain ⟨n,_,rfl⟩ := h
  unfold a ad
  omega

theorem payExact {a w : Nat} {p : Prog}
    (ok : checkLeaf p) (sep : separate p)
    (price : NewDown a (p.at w))
    (off : p.at w%2048≠167 ∧ p.at w%27≠24)
    (gate : AvoidGate p.a p.d) (get : Get a) : Transfer (p.at w) := by
  apply Q19Exact.port ok sep
  rintro i live old rfl
  apply get _ live
  · rintro ((prior|priorExtra)|newExtra)
    · rcases prior with ((((c|j)|j|j)|delta)|e)
      · rcases LTwoK17.splitAll c with x|y
        · exact old x
        · exact off.1 (LTwoK17.phaseAll y)
      · apply off.2
        obtain ⟨r,t,_,_,e⟩ := j
        rw [e]
        unfold J22Rest20Lag3K17Bridge.a J22Rest20Lag3K17Bridge.ad JointGate92V7Last22Guard.edge22
        omega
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



def extra : List Nat := [2,10,21,25,31,39]
def allow (c v : Nat) : Prop :=
  (c=2 ∧ v%2≠0) ∨ (c=10 ∧ v%16≠5) ∨ (c=21 ∧ v%64≠7) ∨
  (c=25 ∧ v%16≠6) ∨ (c=31 ∧ v%16≠15) ∨ (c=39 ∧ v%16≠8)
theorem flex (c v : Nat) (h : allow c v) : AffineFlex ((Q19Mask.row c).at v) 0 := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · have veto : ((Q19Mask.row 2).at v)%256 ≠ 205 := by
      change (270340795788242523602107652636053965+8650905425256642974146616783912694144*v)%256 ≠ 205
      rw [Nat.add_mod, Nat.mul_mod]
      change (205+128*(v%256)%256)%256 ≠ 205
      omega
    unfold AffineFlex
    simp only [Nat.gcd_zero_left]
    refine ⟨by dsimp [Q19Mask.row,Q19Mask.lastP,Prog.at];omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=2) (r:=0) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=3) (r:=2) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=8192) (r:=8191) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=32) (r:=15) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=2048) (r:=1585) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=196608) (r:=45) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=128) (r:=103) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=54) (r:=9) (t:=v) (by decide +kernel)
    · exact veto
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=512) (r:=343) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=2048) (r:=443) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=2048) (r:=797) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=2048) (r:=1387) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=2048) (r:=1431) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=2048) (r:=1563) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=2048) (r:=1917) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=2048) (r:=683) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=2048) (r:=1365) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 2).a) (s:=(Q19Mask.row 2).d) (m:=1179648) (r:=771) (t:=v) (by decide +kernel)
  · have veto : ((Q19Mask.row 10).at v)%2048 ≠ 1917 := by
      change (1351703973945322895370434750625140733+8650905425256642974146616783912694144*v)%2048 ≠ 1917
      rw [Nat.add_mod, Nat.mul_mod]
      change (2045+384*(v%2048)%2048)%2048 ≠ 1917
      omega
    unfold AffineFlex
    simp only [Nat.gcd_zero_left]
    refine ⟨by dsimp [Q19Mask.row,Q19Mask.lastP,Prog.at];omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=2) (r:=0) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=3) (r:=2) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=8192) (r:=8191) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=32) (r:=15) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=2048) (r:=1585) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=196608) (r:=45) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=128) (r:=103) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=54) (r:=9) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=256) (r:=205) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=512) (r:=343) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=2048) (r:=443) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=2048) (r:=797) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=2048) (r:=1387) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=2048) (r:=1431) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=2048) (r:=1563) (t:=v) (by decide +kernel)
    · exact veto
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=2048) (r:=683) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=2048) (r:=1365) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 10).a) (s:=(Q19Mask.row 10).d) (m:=1179648) (r:=771) (t:=v) (by decide +kernel)
  · have veto : ((Q19Mask.row 21).at v)%8192 ≠ 8191 := by
      change (2838578343911308406551884510360135039+8650905425256642974146616783912694144*v)%8192 ≠ 8191
      rw [Nat.add_mod, Nat.mul_mod]
      change (1407+4480*(v%8192)%8192)%8192 ≠ 8191
      omega
    unfold AffineFlex
    simp only [Nat.gcd_zero_left]
    refine ⟨by dsimp [Q19Mask.row,Q19Mask.lastP,Prog.at];omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=2) (r:=0) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=3) (r:=2) (t:=v) (by decide +kernel)
    · exact veto
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=32) (r:=15) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=2048) (r:=1585) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=196608) (r:=45) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=128) (r:=103) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=54) (r:=9) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=256) (r:=205) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=512) (r:=343) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=2048) (r:=443) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=2048) (r:=797) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=2048) (r:=1387) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=2048) (r:=1431) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=2048) (r:=1563) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=2048) (r:=1917) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=2048) (r:=683) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=2048) (r:=1365) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 21).a) (s:=(Q19Mask.row 21).d) (m:=1179648) (r:=771) (t:=v) (by decide +kernel)
  · have veto : ((Q19Mask.row 25).at v)%2048 ≠ 1431 := by
      change (3379259932989848592436048059354678423+8650905425256642974146616783912694144*v)%2048 ≠ 1431
      rw [Nat.add_mod, Nat.mul_mod]
      change (1175+384*(v%2048)%2048)%2048 ≠ 1431
      omega
    unfold AffineFlex
    simp only [Nat.gcd_zero_left]
    refine ⟨by dsimp [Q19Mask.row,Q19Mask.lastP,Prog.at];omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=2) (r:=0) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=3) (r:=2) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=8192) (r:=8191) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=32) (r:=15) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=2048) (r:=1585) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=196608) (r:=45) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=128) (r:=103) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=54) (r:=9) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=256) (r:=205) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=512) (r:=343) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=2048) (r:=443) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=2048) (r:=797) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=2048) (r:=1387) (t:=v) (by decide +kernel)
    · exact veto
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=2048) (r:=1563) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=2048) (r:=1917) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=2048) (r:=683) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=2048) (r:=1365) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 25).a) (s:=(Q19Mask.row 25).d) (m:=1179648) (r:=771) (t:=v) (by decide +kernel)
  · have veto : ((Q19Mask.row 31).at v)%2048 ≠ 443 := by
      change (4190282316607658871262293382846493499+8650905425256642974146616783912694144*v)%2048 ≠ 443
      rw [Nat.add_mod, Nat.mul_mod]
      change (827+384*(v%2048)%2048)%2048 ≠ 443
      omega
    unfold AffineFlex
    simp only [Nat.gcd_zero_left]
    refine ⟨by dsimp [Q19Mask.row,Q19Mask.lastP,Prog.at];omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=2) (r:=0) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=3) (r:=2) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=8192) (r:=8191) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=32) (r:=15) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=2048) (r:=1585) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=196608) (r:=45) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=128) (r:=103) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=54) (r:=9) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=256) (r:=205) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=512) (r:=343) (t:=v) (by decide +kernel)
    · exact veto
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=2048) (r:=797) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=2048) (r:=1387) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=2048) (r:=1431) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=2048) (r:=1563) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=2048) (r:=1917) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=2048) (r:=683) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=2048) (r:=1365) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 31).a) (s:=(Q19Mask.row 31).d) (m:=1179648) (r:=771) (t:=v) (by decide +kernel)
  · have veto : ((Q19Mask.row 39).at v)%2048 ≠ 1387 := by
      change (5271645494764739243030620480835580267+8650905425256642974146616783912694144*v)%2048 ≠ 1387
      rw [Nat.add_mod, Nat.mul_mod]
      change (363+384*(v%2048)%2048)%2048 ≠ 1387
      omega
    unfold AffineFlex
    simp only [Nat.gcd_zero_left]
    refine ⟨by dsimp [Q19Mask.row,Q19Mask.lastP,Prog.at];omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=2) (r:=0) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=3) (r:=2) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=8192) (r:=8191) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=32) (r:=15) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=2048) (r:=1585) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=196608) (r:=45) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=128) (r:=103) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=54) (r:=9) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=256) (r:=205) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=512) (r:=343) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=2048) (r:=443) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=2048) (r:=797) (t:=v) (by decide +kernel)
    · exact veto
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=2048) (r:=1431) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=2048) (r:=1563) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=2048) (r:=1917) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=2048) (r:=683) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=2048) (r:=1365) (t:=v) (by decide +kernel)
    · exact P53Three.affineAvoid (b:=(Q19Mask.row 39).a) (s:=(Q19Mask.row 39).d) (m:=1179648) (r:=771) (t:=v) (by decide +kernel)
def Good (c : Nat) : Prop :=
  (Fixed (Q19Mask.row c) ∧ separate (Q19Mask.row c)) ∧ Var167.neq (Q19Mask.row c) 167 ∧ (Q19Mask.row c).a%Nat.gcd (Q19Mask.row c).d 27 ≠ 24%Nat.gcd (Q19Mask.row c).d 27 ∧ AvoidGate (Q19Mask.row c).a (Q19Mask.row c).d ∧
  AutoRank.check weights522 ⟨Q19Mask.A+Q19Mask.D*c,Q19Mask.D*64,(Q19Mask.row c).a,(Q19Mask.row c).d⟩ = true
instance (c : Nat) : Decidable (Good c) := by unfold Good; infer_instance

theorem table : extra.all (fun c => decide (Good c)) = true := by decide +kernel

theorem paid (c v : Nat) (h : allow c v) (get : Get (Q19Mask.org (c+64*v))) :
    Transfer (Q19Mask.firstP.at (c+64*v)) ∧ Transfer (Q19Mask.mid.at (c+64*v)) ∧ Transfer (Q19Mask.lastP.at (c+64*v)) := by
  have hc : c ∈ extra := by simp [extra]; unfold allow at h; omega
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

    obtain ⟨ok,sep,gate⟩ := inheritLeaf v g.1.1 g.1.2 g.2.2.2.1 (flex c v h)
    have eq : (point (Q19Mask.row c) v).at 0 = (Q19Mask.row c).at v := by simp [point,Prog.at]
    have ph := And.intro (Var167.notPhase v g.2.1) (P53Three.affineAvoid (t:=v) g.2.2.1)
    rw [← eq] at pr ph ⊢
    exact payExact ok sep pr ph gate get

def Guard (u : Nat) := u%64 ∈ Q19Exact.classes ∨ allow (u%64) (u/64)
theorem transfer (u : Nat) (hu : Guard u) (get : Get (Q19Mask.org u)) : Transfer (Q19Mask.org u) := by
  rcases hu with old|new
  · exact (Q19Exact.result u old).2.2 get
  have hp := paid (u%64) (u/64) new
  rw [Nat.mod_add_div] at hp
  exact Rest28Triple.route _ (Q19Mask.link _ (hp get)) get
theorem result (u : Nat) (hu : Guard u) :
    LiveNow (Q19Mask.org u) ∧ ¬K17FirstTwo.Candidate (Q19Mask.org u) ∧
    (Get (Q19Mask.org u) → Transfer (Q19Mask.org u)) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w u)).1,(Rest28Mixed.fresh (Q19Mask.w u)).2,transfer u hu⟩
theorem distinct : (Q19Exact.classes ++ extra).Nodup := by decide +kernel
end Q19Aff
