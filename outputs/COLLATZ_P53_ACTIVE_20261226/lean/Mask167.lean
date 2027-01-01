import Short167
import PortNightSeparation
namespace Mask167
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
set_option maxHeartbeats 150000000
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

open PortNightSeparation (oldRows)
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

def v (r w : Nat) := 1+128*r+4096*w
def A (r : Nat) : Prog := ⟨Exit167.a (1+128*r),49629490343711156465565696⟩
def J (r : Nat) : Prog := ⟨12157665746425527559+1556181178759286886528*r,49797797720297180368896⟩
def K (r : Nat) : Prog := ⟨8*(J r).a+5,8*(J r).d⟩
def C (r : Nat) : Prog := ⟨54709495858914874017+7002815304416790989376*r,224090089741337311660032⟩
def brief (r : Nat) := meet (yp (J r)) 12 (xp (C r)) 11
def enabled (r : Nat) := decide (r≠6 ∧ r≠22 ∧ r≠30)
def Good (r w : Nat) := r<32 ∧ enabled r=true ∧ (r=9 → w%274877906944≠119357103435)
def Cut (i : Nat) := ∃ r w, Good r w ∧ i=(A r).at w
def Candidate (i : Nat) := Joint1001.Candidate i ∨ Cut i
def Other (i : Nat) := ∃ r w, Good r w ∧ r≥2 ∧ i=(A r).at w
def special : Nat×Nat := (922377397469575,10133099161583616)
def clean (p : Prog) := oldRows.all fun z => decide
    (p.a%Nat.gcd p.d z.2 ≠ z.1%Nat.gcd p.d z.2 ∨ z=special)
def avoid (q : Nat) : Prop :=
  q ≠ 73 ∧ q ≠ 85 ∧ q ≠ 1107 ∧ q ≠ 167 ∧ q ≠ 105 ∧ q ≠ 273 ∧ q ≠ 5 ∧
  q ≠ 17 ∧ q ≠ 1873 ∧ q ≠ 1793 ∧ q ≠ 721 ∧ q ≠ 1855 ∧ q ≠ 1001 ∧ q ≠ 149 ∧
  q ≠ 1109 ∧ q ≠ 1437 ∧ q ≠ 1309 ∧ q ≠ 413 ∧ q ≠ 1465 ∧ q ≠ 1785 ∧ q ≠ 1019
instance (q : Nat) : Decidable (avoid q) := by unfold avoid; infer_instance

def valid (r : Nat) (p : Prog) : Prop :=
   AffineFlex p.a p.d ∧
   masks.all (fun z => decide (p.a%Nat.gcd p.d z.1 ≠ z.2%Nat.gcd p.d z.1))=true ∧
   p.a%Nat.gcd p.d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd p.d R107Adaptive.row.d ∧
   avoid (p.a%2048) ∧ p.d%2048=0 ∧ clean p=true ∧
   (p.a%Nat.gcd p.d special.2 ≠ special.1%Nat.gcd p.d special.2 ∨ (r=9 ∧ p=J 9)) ∧
   AutoRank.check weights522 ⟨(A r).a,(A r).d,p.a,p.d⟩ = true
instance (r : Nat) (p : Prog) : Decidable (valid r p) := by unfold valid; infer_instance
def row (r : Nat) : Prop :=
  meet (xp (A r)) 60 (xp (J r)) 12=true ∧
  meet (yp (C r)) 0 (yp (A r)) 49=true ∧
  valid r (J r) ∧ valid r (C r) ∧
  (brief r=true ∨ (meet (yp (J r)) 12 (xp (K r)) 15=true ∧
    meet (yp (K r)) 15 (xp (C r)) 11=true ∧ valid r (K r)))
instance (r : Nat) : Decidable (row r) := by unfold row; infer_instance
theorem table (r w : Nat) (h : Good r w) : row r := by
  have check : (List.range 32).all (fun n => decide (enabled n=true → row n))=true := by decide +kernel
  have ok : enabled r=true → row r := of_decide_eq_true (List.all_eq_true.mp check r (List.mem_range.mpr h.1))
  exact ok h.2.1

set_option maxHeartbeats 1500000
theorem no_old {r w : Nat} {p : Prog} (h : Good r w) (hc : clean p=true)
    (hs : p.a%Nat.gcd p.d special.2 ≠ special.1%Nat.gcd p.d special.2 ∨ (r=9 ∧ p=J 9)) :
    ¬Net15.Removed (p.at w) := by
  intro old
  obtain ⟨z,hz,u,eq⟩ := PortNightSeparation.old_in _ old
  have dis : p.a%Nat.gcd p.d z.2 ≠ z.1%Nat.gcd p.d z.2 := by
    rcases of_decide_eq_true (List.all_eq_true.mp hc z hz) with dis|e
    · exact dis
    · subst z
      rcases hs with dis|⟨rfl,rfl⟩
      · exact dis
      · have bad := h.2.2 rfl
        change 14017788274580007506311+49797797720297180368896*w =
            922377397469575+10133099161583616*u at eq
        have reduced : 380256818364871149 + 1350851717672992089*w = 274877906944*u := by
          apply Nat.eq_of_mul_eq_mul_left (show 0 < 36864 by decide)
          apply Nat.add_left_cancel (n:=922377397469575)
          rw [Nat.mul_add, ←Nat.mul_assoc, ←Nat.add_assoc, ←Nat.mul_assoc]
          exact eq
        have m := congrArg (fun z : Nat => (119357103435 + 112115219177*z)%274877906944) reduced
        dsimp only at m
        rw [Nat.mul_add, ←Nat.add_assoc, ←Nat.mul_assoc, ←Nat.mul_assoc,
            Nat.add_mod, Nat.mul_mod, Nat.add_mod 119357103435 (112115219177 * 274877906944 * u),
            Nat.mul_mod (112115219177 * 274877906944) u] at m
        change (0 + 1 * (w%274877906944)%274877906944)%274877906944 =
          (119357103435 + 0 * (u%274877906944)%274877906944)%274877906944 at m
        simp only [Nat.one_mul,Nat.zero_add,Nat.mod_mod,Nat.zero_mul,Nat.add_zero] at m
        exact (bad m).elim
  apply dis
  change p.a+p.d*w = _ at eq
  have g := congrArg (fun x : Nat => x % Nat.gcd p.d z.2) eq
  dsimp only at g
  rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left p.d z.2),
      Nat.add_mod z.1 (z.2*u),Nat.mul_mod z.2 u,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right p.d z.2)] at g
  simpa only [Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] using g

theorem port {r w : Nat} {p : Prog} (h : Good r w) (s : valid r p)
    (get : ∀ i, LiveNow i → ¬Joint1001.Candidate i → i%2048≠167 →
       NewDown ((A r).at w) i → Transfer i) : Transfer (p.at w) := by
  by_cases ng : Fusion701Pruned.NeighborGuard (p.at w)
  · exact P53Flex.neighborTransfer ng
  by_cases dr : Base0Direct27.Direct (p.at w)
  · exact Base0Direct27.transfer _ dr
  by_cases fv : CollatzResidualBase0Rank0A11Favorable.Removed (p.at w)
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fv
  obtain ⟨hf,hm,hr,hp,hd,hc,hs,price⟩ := s
  have hn : ∀ m n, (m,n) ∈ masks → (p.at w)%m≠n :=
    fun m n mem => P53Three.affineAvoid (t:=w) (of_decide_eq_true (List.all_eq_true.mp hm (m,n) mem))
  have old : WasPending (p.at w) := before (affineFlex _ _ w hf) hn (retain w hr) ng dr fv
  have ho := no_old h hc hs
  have phase : (p.at w)%2048=p.a%2048 := by
    unfold Prog.at
    rw [Nat.add_mod,Nat.mul_mod,hd]
    simp
  rw [←phase] at hp
  unfold avoid at hp
  rcases hp with ⟨s73,s85,s1107,s167,s105,s273,s5,s17,s1873,s1793,s721,s1855,s1001,s149,s1,s2,s3,s4,s6,s7,s8⟩
  refine get _ ?_ ?_ s167 (AutoRank.sound weights522 ⟨(A r).a,(A r).d,p.a,p.d⟩ price w)
  all_goals clear hs h ng dr fv hn hr hm hf price hd phase get hc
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
                    have e := congrArg (fun z : Nat => z%2048) eq
                    change i%2048=Net11.target u t%2048 at e
                    rw [Net11.target_phase] at e
                    cases u <;> simp only [Net11.phase] at e <;> first | exact s1 e | exact s2 e | exact s3 e | exact s4 e | exact s6 e | exact s7 e | exact s8 e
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
theorem route (r w : Nat) (h : Good r w)
    (get : ∀ i, LiveNow i → ¬Joint1001.Candidate i → i%2048≠167 →
       NewDown ((A r).at w) i → Transfer i) : Transfer ((A r).at w) := by
  obtain ⟨hl,hr,hj,hc,rest⟩ := table r w h
  have l := shift_meet _ _ _ _ hl w
  have z := shift_meet _ _ _ _ hr w
  rw [xp_at,xp_at] at l
  rw [yp_at,yp_at] at z
  intro x
  apply z
  apply port h hc get
  have m := port h hj get (l x)
  rcases rest with short|⟨u,vv,k⟩
  · have q := shift_meet (yp (J r)) 12 (xp (C r)) 11 short w
    rw [yp_at,xp_at] at q
    exact q m
  · have y := shift_meet _ _ _ _ u w
    have q := shift_meet _ _ _ _ vv w
    rw [yp_at,xp_at] at y q
    exact q (port h k get (y m))
theorem priced (r w : Nat) (h : Good r w) (ih : Below ((A r).at w)) : Transfer ((A r).at w) :=
  route r w h (fun i l _ _ down => ih i l down)
theorem origin (r w : Nat) : (A r).at w = LR167.a (2+81*(1048576*v r w)) := by
  simp only [A,Prog.at,Exit167.a,v,LR167.a]
  omega
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl z))
  · intro f i l o
    by_cases h : Cut i
    · obtain ⟨r,w,h,rfl⟩ := h
      apply route r w h
      intro j hj out ph _
      apply f j hj
      rintro (old|⟨u,t,_,rfl⟩)
      · exact out old
      · rw [origin] at ph
        unfold LR167.a at ph
        omega
    · exact f i l (fun z => z.elim o h)
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Candidate i) ↔ Cut i := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact c
  · intro c
    refine ⟨?_,?_,.inr c⟩ <;> obtain ⟨r,w,_,rfl⟩ := c <;> rw [origin]
    · exact (LR167.fresh _).1
    · exact (LR167.fresh _).2
theorem distinct {r w s t : Nat} (hr : r<32) (hs : s<32)
    (eq : (A r).at w=(A s).at t) : r=s ∧ w=t := by
  simp only [origin,LR167.a,v] at eq
  omega
theorem partition (i : Nat) : Cut i ↔ (Short167.Cut i ∨ Pair167.Cut i) ∨ Other i := by
  constructor
  · rintro ⟨r,w,h,rfl⟩
    by_cases z : r=0
    · subst r; exact .inl (.inl ⟨w,rfl⟩)
    by_cases o : r=1
    · subst r; exact .inl (.inr ⟨w,rfl⟩)
    exact .inr ⟨r,w,h,by omega,rfl⟩
  · rintro ((⟨w,rfl⟩|⟨w,rfl⟩)|⟨r,w,h,_,rfl⟩)
    · exact ⟨0,w,⟨by decide,by decide,by omega⟩,rfl⟩
    · exact ⟨1,w,⟨by decide,by decide,by omega⟩,rfl⟩
    · exact ⟨r,w,h,rfl⟩
end Mask167
