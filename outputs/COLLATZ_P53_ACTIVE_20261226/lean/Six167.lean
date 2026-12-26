import WideOdd167
namespace Six167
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




def keys : List Nat := [34,42,72,92,102,116]
def src (r : Nat) : Prog := ⟨Exit167.a (1+2*r),12116574790945106558976*256⟩
def first (r : Nat) : Prog := ⟨Exit167.b r,12157665459056928801*128⟩
def lastP (r : Nat) : Prog := ⟨Exit167.c r,109418989131512359209*128⟩
def org (r w : Nat) := Exit167.a (1+2*(r+128*w))
def Extra (i : Nat) := ∃ r ∈ keys, ∃ w, i=org r w
def Candidate (i : Nat) := WideOdd167.Candidate i ∨ Extra i
def Union (i : Nat) := WideOdd167.Union i ∨ Extra i
theorem unionResidue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨r,_,w,rfl⟩
  · exact WideOdd167.unionResidue old
  · unfold org Exit167.a; omega
theorem separation (t : Nat) : ¬Union (Exit167.b t) ∧ ¬Union (Exit167.c t) := by
  constructor <;> intro h <;> have e := unionResidue h
  · unfold Exit167.b at e; omega
  · unfold Exit167.c at e; omega
def off128 (q : Nat) : Prop :=
  q ≠ (73%128) ∧ q ≠ (85%128) ∧ q ≠ (1107%128) ∧ q ≠ (167%128) ∧ q ≠ (105%128) ∧ q ≠ (273%128) ∧ q ≠ (5%128) ∧
  q ≠ (17%128) ∧ q ≠ (1873%128) ∧ q ≠ (1793%128) ∧ q ≠ (721%128) ∧ q ≠ (1855%128) ∧ q ≠ (1001%128) ∧ q ≠ (149%128) ∧
  q ≠ (1109%128) ∧ q ≠ (1437%128) ∧ q ≠ (1309%128) ∧ q ≠ (413%128) ∧ q ≠ (1465%128) ∧ q ≠ (1785%128) ∧ q ≠ (1019%128)
instance (q : Nat) : Decidable (off128 q) := by unfold off128; infer_instance


theorem lift128 {i : Nat} (h : off128 (i%128)) : avoid (i%2048) := by
  unfold off128 at h
  unfold avoid
  simp only [ne_eq] at *
  omega
def checkLeaf (r : Nat) (p : Prog) : Prop :=
   AffineFlex p.a p.d ∧
   masks.all (fun z => decide (p.a%Nat.gcd p.d z.1 ≠ z.2%Nat.gcd p.d z.1))=true ∧
   p.a%Nat.gcd p.d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd p.d R107Adaptive.row.d ∧
   off128 (p.a%128) ∧ p.d%128=0 ∧ clean p=true ∧
   (p.a%Nat.gcd p.d special.2 ≠ special.1%Nat.gcd p.d special.2) ∧
   AutoRank.check weights522 ⟨(src r).a,(src r).d,p.a,p.d⟩ = true
instance (r : Nat) (p : Prog) : Decidable (checkLeaf r p) := by unfold checkLeaf; infer_instance

theorem table (r : Nat) (h : r ∈ keys) :
    checkLeaf r (first r) ∧ checkLeaf r (lastP r) := by
  have ok : keys.all (fun k => decide (checkLeaf k (first k) ∧ checkLeaf k (lastP k)))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok r h)
theorem origin (r w : Nat) : (src r).at w = org r w := by
  unfold src Prog.at org Exit167.a
  dsimp
  omega
theorem port {r w : Nat} {p : Prog} (s : checkLeaf r p)
    (get : ∀ i, LiveNow i → ¬Joint1001.Candidate i → i=p.at w →
       NewDown ((src r).at w) i → Transfer i) : Transfer (p.at w) := by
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
  have ho := no_old (r:=0) (w:=w) (p:=p) ⟨by decide,by decide,by omega⟩ hc (.inl hs)
  have phase : (p.at w)%128=p.a%128 := by
    unfold Prog.at
    rw [Nat.add_mod,Nat.mul_mod,hd]
    simp
  rw [←phase] at hp
  replace hp := lift128 hp
  unfold avoid at hp
  rcases hp with ⟨s73,s85,s1107,s167,s105,s273,s5,s17,s1873,s1793,s721,s1855,s1001,s149,s1,s2,s3,s4,s6,s7,s8⟩
  refine get _ ?_ ?_ rfl (AutoRank.sound weights522 ⟨(src r).a,(src r).d,p.a,p.d⟩ price w)
  all_goals clear hs ng dr fv hn hr hm hf price hd phase get hc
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

theorem route (r w : Nat) (h : r ∈ keys)
    (get : ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
       NewDown (org r w) i → Transfer i) : Transfer (org r w) := by
  have e : (first r).at w=Exit167.b (r+128*w) := by
    unfold first Prog.at Exit167.b; dsimp; omega
  have f : (lastP r).at w=Exit167.c (r+128*w) := by
    unfold lastP Prog.at Exit167.c; dsimp; omega
  apply Exit167.odd
  · rw [← e]
    apply port (table r h).1
    intro i l o hi d
    rw [origin] at d
    exact get i l o (by rw [hi,e]; exact (separation _).1) d
  · rw [← f]
    apply port (table r h).2
    intro i l o hi d
    rw [origin] at d
    exact get i l o (by rw [hi,f]; exact (separation _).2) d

theorem priced (r w : Nat) (h : r ∈ keys) (ih : Below (org r w)) : Transfer (org r w) :=
  route r w h (fun i l _ _ d => ih i l d)
theorem fresh (r w : Nat) (hr : r ∈ keys) : LiveNow (org r w) ∧ ¬WideOdd167.Candidate (org r w) := by
  have f := LR167.fresh (2+81*(1048576*(1+2*(r+128*w))))
  rw [show LR167.a (2+81*(1048576*(1+2*(r+128*w))))=org r w by unfold org Exit167.a LR167.a; omega] at f
  simp [keys] at hr
  refine ⟨f.1,?_⟩
  rintro ((((((o|h)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)
  · exact f.2 o
  · obtain ⟨n,e⟩ := (Full167.parametrization _).mp h
    unfold org Exit167.a at e
    omega
  · unfold org Hold167.org Exit167.a at e; omega
  · unfold org Odd167.org Exit167.a at e; omega
  · unfold org Input167.org Exit167.a at e; omega
  · unfold org Relax167.org Exit167.a at e; omega
  · unfold org WideOdd167.org Exit167.a at e; omega

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬WideOdd167.Candidate i ∧ Candidate i) ↔ Extra i := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact c
  · rintro ⟨r,h,w,rfl⟩
    exact ⟨(fresh r w h).1,(fresh r w h).2,.inr ⟨r,h,w,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl z))))))))
  · intro f
    apply WideOdd167.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨r,h,w,rfl⟩ := h
      apply route r w h
      intro j live old out _
      apply f j live
      rintro (((((((prior|u)|v)|p)|q)|d)|e)|x)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl u))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr v))))))
      · exact out (.inl (.inl (.inl (.inl (.inr p)))))
      · exact out (.inl (.inl (.inl (.inr q))))
      · exact out (.inl (.inl (.inr d)))
      · exact out (.inl (.inr e))
      · exact out (.inr x)
    · exact f i l (fun z => z.elim o h)
end Six167
