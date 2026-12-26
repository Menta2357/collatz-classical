import Bridge30
namespace Full167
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

theorem port {r w : Nat} {p : Prog} (h : p≠Mask167.J 9) (s : valid r p)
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
  have ho := no_old (r:=0) (w:=w) ⟨by decide,by decide,by omega⟩ hc (.inl (hs.resolve_right (fun e => h e.2)))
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

def a (s : Nat) := 1082131523751+11888133931008*s
private theorem alive (t : Nat) : LiveNow (a t) ∧ ¬Net15.Removed (a t) := by
  have hp : PortNightLive.InPhase ((a t)%2048) := by unfold PortNightLive.InPhase a; omega
  obtain ⟨hl,ho⟩ := PortNightLive.alive 1082131523751 11888133931008 t (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hp (by omega)
  refine ⟨hl,?_⟩
  rintro (old|⟨⟨p,v⟩,eq⟩)
  · exact ho old
  · have ht := Net15.target_phase p v
    have dis : ¬PortNightLive.InPhase (Net15.phase p) := by
      cases p <;> unfold PortNightLive.InPhase Net15.phase <;> decide
    change a t=Net15.target p v at eq
    exact dis (by rwa [←ht,←eq])

theorem sourceFresh (s : Nat) : LiveNow (a s) ∧ ¬Joint1001.Candidate (a s) := by
  obtain ⟨hl,ho⟩ := alive s
  refine ⟨hl,?_⟩
  have hp : a s % 2048 = 167 := by unfold a; omega
  rintro (old|uv)
  rcases old with old|⟨t,eq⟩
  · rcases old with old|⟨t,eq⟩
    · rcases old with old|⟨t,eq⟩
      · rcases old with old|⟨t,eq⟩
        · rcases old with old|⟨t,eq⟩
          · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp old with old|⟨t,eq⟩
            · rcases old with old|⟨t,eq⟩
              · rcases old with (old|⟨t,eq⟩)|⟨t,eq⟩
                · rcases old with prev|⟨⟨p,v⟩,eq⟩
                  · exact ho prev
                  · change a s=Net11.target p v at eq
                    rw [eq,Net11.target_phase] at hp
                    cases p <;> simp [Net11.phase] at hp
                · unfold Down273.J at eq; omega
                · unfold Down273.A at eq; omega
              · unfold Blind2.O at eq; omega
            · omega
          · unfold Full2065.a at eq; omega
        · unfold Full2065.c at eq; omega
      · unfold No1873.k at eq; omega
    · unfold No1793.p at eq; omega
  · unfold No1793.q at eq; omega
  · rcases uv with ⟨t,eq⟩|⟨t,eq⟩
    · unfold No1855.u at eq; omega
    · unfold No1855.v at eq; omega


def w9 (t : Nat) := 119357103435 + 274877906944*t
def idx (t : Nat) := 586564958910541431+1350851717672992089*t
def Family (i : Nat) := ∃ r w, r<32 ∧ i=(A r).at w
def Candidate (i : Nat) := Joint1001.Candidate i ∨ Family i
theorem parametrization (i : Nat) : Family i ↔ ∃ n, i=Exit167.a (1+128*n) := by
  constructor
  · rintro ⟨r,w,_,rfl⟩
    exact ⟨r+32*w,by simp only [A,Prog.at,Exit167.a]; omega⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n%32,n/32,by omega,by simp only [A,Prog.at,Exit167.a]; omega⟩
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Candidate i) ↔ Family i := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact c
  · intro c
    refine ⟨?_,?_,.inr c⟩ <;> obtain ⟨r,w,_,rfl⟩ := c <;> rw [origin]
    · exact (LR167.fresh _).1
    · exact (LR167.fresh _).2
theorem outside (t : Nat) : ¬Family (a (idx t)) := by
  intro h
  obtain ⟨n,e⟩ := (parametrization _).mp h
  have x : a (idx t)%1594323=1262172 := by unfold a idx; omega
  have y : Exit167.a (1+128*n)%1594323=199290 := by unfold Exit167.a; omega
  rw [e,y] at x
  contradiction
theorem cost (t : Nat) : NewDown ((A 9).at (w9 t)) (a (idx t)) := by
  have ok : AutoRank.check weights522
    ⟨5923632212394636614758239898468133031,13642050428376781842556391325406593024,
    6973162790764720900205811116199,16059106140628736429276855795712⟩ = true := by decide +kernel
  rw [show (A 9).at (w9 t)=5923632212394636614758239898468133031+13642050428376781842556391325406593024*t by
        simp only [A,Prog.at,Exit167.a,w9]; omega,
      show a (idx t)=6973162790764720900205811116199+16059106140628736429276855795712*t by unfold a idx; omega]
  exact AutoRank.sound weights522 _ ok t
def Supply (r w : Nat) := ∀ j, LiveNow j → ¬Joint1001.Candidate j → ¬Family j →
  NewDown ((A r).at w) j → Transfer j
theorem narrow {r w : Nat} (get : Supply r w) : Sub22.Supply r w := by
  intro j hj out ph down
  apply get j hj out _ down
  rintro ⟨u,t,_,rfl⟩
  rw [origin] at ph
  unfold LR167.a at ph
  omega
theorem restored (t : Nat) (get : Supply 9 (w9 t)) : Transfer ((Mask167.J 9).at (w9 t)) := by
  have e : (Mask167.J 9).at (w9 t)=Ports45.target .p44 (idx t) := by
    simp only [Mask167.J,Prog.at,w9,Ports45.target,idx]; omega
  rw [e]
  have h := sourceFresh (idx t)
  exact Ports45.bridge44 _ (get _ h.1 h.2 (outside t) (cost t))
theorem exception (t : Nat) (get : Supply 9 (w9 t)) : Transfer ((A 9).at (w9 t)) := by
  have hh : meet (xp (A 9)) 60 (xp (Mask167.J 9)) 12=true ∧
      meet (yp (Mask167.J 9)) 12 (xp (Mask167.K 9)) 15=true ∧
      meet (yp (Mask167.K 9)) 15 (xp (C 9)) 11=true ∧
      meet (yp (C 9)) 0 (yp (A 9)) 49=true ∧ valid 9 (Mask167.K 9) ∧ valid 9 (C 9) := by decide +kernel
  obtain ⟨e1,e2,e3,e4,hk,hc⟩ := hh
  have l := shift_meet _ _ _ _ e1 (w9 t)
  have m := shift_meet _ _ _ _ e2 (w9 t)
  have n := shift_meet _ _ _ _ e3 (w9 t)
  have z := shift_meet _ _ _ _ e4 (w9 t)
  rw [xp_at,xp_at] at l
  rw [yp_at,xp_at] at m n
  rw [yp_at,yp_at] at z
  intro x
  have y := restored t get (l x)
  have k := port (by intro eq; have := congrArg Prog.a eq; revert this; decide : Mask167.K 9 ≠ Mask167.J 9) hk (narrow get) (m y)
  exact z (port (by intro eq; have := congrArg Prog.a eq; revert this; decide : C 9 ≠ Mask167.J 9) hc (narrow get) (n k))
theorem selector (r w : Nat) (hr : r<32) (get : Supply r w) : Transfer ((A r).at w) := by
  by_cases h : r=6
  · subst r; exact Tail6.route w (narrow get)
  by_cases k : r=22
  · subst r; exact Sub22.route w (narrow get)
  by_cases m : r=30
  · subst r; exact Bridge30.route w (narrow get)
  by_cases ex : r=9 ∧ w%274877906944=119357103435
  · obtain ⟨rfl,e⟩ := ex
    have eq : w=w9 (w/274877906944) := by unfold w9; omega
    rw [eq] at get ⊢
    exact exception _ get
  exact Mask167.route r w ⟨hr,by unfold enabled; exact decide_eq_true (show r≠6 ∧ r≠22 ∧ r≠30 from ⟨h,k,m⟩),by omega⟩ (narrow get)
theorem priced (i : Nat) (hi : Family i) (ih : Below i) : Transfer i := by
  obtain ⟨r,w,h,rfl⟩ := hi
  exact selector r w h (fun j l _ _ down => ih j l down)
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl z))
  · intro f i l o
    by_cases h : Family i
    · obtain ⟨r,w,h,rfl⟩ := h
      exact selector r w h (fun j live old out _ => f j live (fun e => e.elim old out))
    · exact f i l (fun z => z.elim o h)
end Full167
