import Mask167
namespace Sub22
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

theorem port {r w : Nat} {p : Prog} (h : r≠9) (s : valid r p)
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
  have ho := no_old (r:=0) (w:=w) ⟨by decide,by decide,by omega⟩ hc (.inl (hs.resolve_right (fun e => h e.1)))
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

def F (r : Nat) : Prog := ⟨(8192*(Mask167.J r).a+5959)/729,8192*(Mask167.J r).d/729⟩
def B (r : Nat) : Prog := ⟨3*(F r).a,3*(F r).d⟩
def Allowed (r : Nat) := r=22 ∨ r=6
theorem books {r : Nat} (h : Allowed r) :
    meet (xp (A r)) 60 (xp (B r)) 25=true ∧
    meet (yp (B r)) 25 (xp (F r)) 25=true ∧
    meet (yp (F r)) 25 (xp (K r)) 15=true ∧
    meet (yp (K r)) 15 (xp (C r)) 11=true ∧
    meet (yp (C r)) 0 (yp (A r)) 49=true ∧
    valid r (B r) ∧ valid r (F r) ∧ valid r (K r) := by
  rcases h with rfl|rfl <;> decide +kernel
theorem last : valid 22 (C 22) := by decide +kernel
def Supply (r w : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → i%2048≠167 →
       NewDown ((A r).at w) i → Transfer i
theorem bridge {r w : Nat} (h : Allowed r) (get : Supply r w)
    (tail : Transfer ((C r).at w)) : Transfer ((A r).at w) := by
  obtain ⟨e1,e2,e3,e4,e5,hb,hf,hk⟩ := books h
  have hn : r≠9 := by unfold Allowed at h; omega
  have a1 := shift_meet _ _ _ _ e1 w
  have a2 := shift_meet _ _ _ _ e2 w
  have a3 := shift_meet _ _ _ _ e3 w
  have a4 := shift_meet _ _ _ _ e4 w
  have a5 := shift_meet _ _ _ _ e5 w
  rw [xp_at,xp_at] at a1
  rw [yp_at,xp_at] at a2 a3 a4
  rw [yp_at,yp_at] at a5
  intro x
  exact a5 (tail (a4 (port hn hk get (a3 (port hn hf get (a2 (port hn hb get (a1 x))))))))
theorem route (w : Nat) (get : Supply 22 w) : Transfer ((A 22).at w) :=
  bridge (.inl rfl) get (port (by decide : 22≠9) last get)
theorem priced (w : Nat) (ih : Below ((A 22).at w)) : Transfer ((A 22).at w) :=
  route w (fun i l _ _ down => ih i l down)
theorem debt6 (w : Nat) (ih : Below ((A 6).at w)) (tail : Transfer ((C 6).at w)) :
    Transfer ((A 6).at w) :=
  bridge (.inr rfl) (fun i l _ _ down => ih i l down) tail
def Extra (i : Nat) := ∃ w, i=(A 22).at w
def UnionCut (i : Nat) := Mask167.Candidate i ∨ Extra i
theorem disjoint {i : Nat} (hx : Extra i) : LiveNow i ∧ ¬Mask167.Candidate i := by
  obtain ⟨w,rfl⟩ := hx
  have f := LR167.fresh (2+81*(1048576*v 22 w))
  rw [←origin] at f
  refine ⟨f.1,?_⟩
  rintro (p|⟨r,t,h,e⟩)
  · exact f.2 p
  · have eq := (distinct (by decide : 22<32) h.1 e).1
    subst r
    exact (by decide : enabled 22 ≠ true) h.2.1
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest UnionCut := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl z)))
  · intro f
    apply Mask167.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,rfl⟩ := h
      apply route w
      intro j hj out ph _
      apply f j hj
      rintro ((old|⟨u,t,_,rfl⟩)|⟨t,rfl⟩)
      · exact out old
      all_goals rw [origin] at ph; unfold LR167.a at ph; omega
    · exact f i l (fun z => z.elim o h)
end Sub22
