import Six167
namespace Var167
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




abbrev Key := Nat × Nat
def batch0 : List Key := [(2, 256), (20, 256), (24, 256), (54, 256), (58, 256), (68, 256), (112, 256), (132, 256), (134, 256), (144, 256), (174, 256), (180, 256), (188, 256), (194, 256), (248, 256)]
def batch1 : List Key := [(4, 512), (14, 512), (16, 512), (36, 512), (38, 512), (40, 512), (48, 512), (52, 512), (60, 512), (66, 512), (70, 512), (78, 512), (80, 512), (88, 512), (104, 512), (110, 512), (124, 512), (130, 512), (138, 512), (186, 512), (198, 512), (208, 512), (216, 512), (218, 512), (226, 512), (232, 512), (238, 512), (252, 512), (264, 512), (278, 512), (302, 512), (312, 512), (330, 512), (340, 512), (362, 512), (374, 512), (392, 512), (398, 512), (412, 512), (424, 512), (440, 512), (502, 512), (506, 512)]
def batch2 : List Key := [(90, 1024), (120, 1024), (142, 1024), (156, 1024), (250, 1024), (270, 1024), (296, 1024), (308, 1024), (334, 1024), (376, 1024), (394, 1024), (404, 1024), (406, 1024), (432, 1024), (458, 1024), (462, 1024), (464, 1024), (472, 1024), (474, 1024), (482, 1024), (490, 1024), (518, 1024), (520, 1024), (534, 1024), (558, 1024), (568, 1024), (586, 1024), (610, 1024), (630, 1024), (648, 1024), (662, 1024), (678, 1024), (688, 1024), (696, 1024), (714, 1024), (718, 1024), (724, 1024), (752, 1024), (772, 1024), (774, 1024), (796, 1024), (804, 1024), (806, 1024), (816, 1024), (834, 1024), (838, 1024), (848, 1024), (856, 1024), (866, 1024), (872, 1024), (878, 1024), (890, 1024), (892, 1024), (898, 1024), (920, 1024), (934, 1024), (1000, 1024), (1020, 1024)]
def batch3 : List Key := [(6, 2048), (22, 2048), (56, 2048), (106, 2048), (148, 2048), (152, 2048), (168, 2048), (176, 2048), (234, 2048), (284, 2048), (292, 2048), (294, 2048), (304, 2048), (336, 2048), (344, 2048), (354, 2048), (360, 2048), (366, 2048), (378, 2048), (380, 2048), (408, 2048), (422, 2048), (496, 2048), (602, 2048), (632, 2048), (664, 2048), (680, 2048), (746, 2048), (762, 2048), (782, 2048), (808, 2048), (906, 2048), (918, 2048), (970, 2048), (974, 2048), (994, 2048), (1002, 2048), (1008, 2048), (1032, 2048), (1052, 2048), (1070, 2048), (1098, 2048), (1122, 2048), (1142, 2048), (1146, 2048), (1160, 2048), (1174, 2048), (1190, 2048), (1208, 2048), (1226, 2048), (1230, 2048), (1236, 2048), (1264, 2048), (1270, 2048), (1284, 2048), (1286, 2048), (1296, 2048), (1340, 2048), (1350, 2048), (1370, 2048), (1410, 2048), (1466, 2048), (1492, 2048), (1512, 2048), (1518, 2048), (1532, 2048), (1642, 2048), (1658, 2048), (1678, 2048), (1782, 2048), (1808, 2048), (1844, 2048), (1852, 2048), (1870, 2048), (1882, 2048), (1912, 2048), (1978, 2048), (2000, 2048), (2004, 2048), (2008, 2048), (2030, 2048)]

def keys := batch0 ++ batch1 ++ batch2 ++ batch3
def src (r : Key) : Prog := ⟨Exit167.a (1+2*r.1),12116574790945106558976*(2*r.2)⟩
def first (r : Key) : Prog := ⟨Exit167.b r.1,12157665459056928801*r.2⟩
def lastP (r : Key) : Prog := ⟨Exit167.c r.1,109418989131512359209*r.2⟩
def org (r : Key) (w : Nat) := Exit167.a (1+2*(r.1+r.2*w))
def Extra (i : Nat) := ∃ r ∈ keys, ∃ w, i=org r w
def Candidate (i : Nat) := Six167.Candidate i ∨ Extra i
def Union (i : Nat) := Six167.Union i ∨ Extra i
theorem unionResidue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨r,_,w,rfl⟩
  · exact Six167.unionResidue old
  · unfold org Exit167.a; omega
theorem separation (t : Nat) : ¬Union (Exit167.b t) ∧ ¬Union (Exit167.c t) := by
  constructor <;> intro h <;> have e := unionResidue h
  · unfold Exit167.b at e; omega
  · unfold Exit167.c at e; omega

def neq (p : Prog) (n : Nat) : Prop := p.a%Nat.gcd p.d 2048 ≠ n%Nat.gcd p.d 2048
instance (p : Prog) (n : Nat) : Decidable (neq p n) := by unfold neq; infer_instance
theorem notPhase {p : Prog} {n : Nat} (w : Nat) (h : neq p n) : (p.at w)%2048≠n := by
  intro e
  apply P53Three.affineAvoid (t:=w) h
  exact e
def off (p : Prog) : Prop := neq p 73 ∧ neq p 85 ∧ neq p 1107 ∧ neq p 167 ∧ neq p 105 ∧ neq p 273 ∧ neq p 5 ∧ neq p 17 ∧ neq p 1873 ∧ neq p 1793 ∧ neq p 721 ∧ neq p 1855 ∧ neq p 1001 ∧ neq p 149 ∧ neq p 1109 ∧ neq p 1437 ∧ neq p 1309 ∧ neq p 413 ∧ neq p 1465 ∧ neq p 1785 ∧ neq p 1019
instance (p : Prog) : Decidable (off p) := by unfold off; infer_instance
theorem liftOff {p : Prog} (w : Nat) (h : off p) : avoid ((p.at w)%2048) := by
  obtain ⟨s73,s85,s1107,s167,s105,s273,s5,s17,s1873,s1793,s721,s1855,s1001,s149,s1109,s1437,s1309,s413,s1465,s1785,s1019⟩ := h
  exact ⟨notPhase w s73,notPhase w s85,notPhase w s1107,notPhase w s167,notPhase w s105,notPhase w s273,notPhase w s5,notPhase w s17,notPhase w s1873,notPhase w s1793,notPhase w s721,notPhase w s1855,notPhase w s1001,notPhase w s149,notPhase w s1109,notPhase w s1437,notPhase w s1309,notPhase w s413,notPhase w s1465,notPhase w s1785,notPhase w s1019⟩
def checkLeaf (r : Key) (p : Prog) : Prop :=
   AffineFlex p.a p.d ∧
   masks.all (fun z => decide (p.a%Nat.gcd p.d z.1 ≠ z.2%Nat.gcd p.d z.1))=true ∧
   p.a%Nat.gcd p.d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd p.d R107Adaptive.row.d ∧
   off p ∧ clean p=true ∧
   (p.a%Nat.gcd p.d special.2 ≠ special.1%Nat.gcd p.d special.2) ∧
   AutoRank.check weights522 ⟨(src r).a,(src r).d,p.a,p.d⟩ = true
instance (r : Key) (p : Prog) : Decidable (checkLeaf r p) := by unfold checkLeaf; infer_instance


def apart (r : Key) (a m : Nat) : Prop :=
  (1+2*r.1)%Nat.gcd (2*r.2) m ≠ a%Nat.gcd (2*r.2) m
instance (r : Key) (a m : Nat) : Decidable (apart r a m) := by unfold apart; infer_instance
theorem sep {r : Key} {a m : Nat} (w : Nat) (h : apart r a m) :
    (1+2*(r.1+r.2*w))%m ≠ a%m := by
  intro e
  have hh : (1+2*r.1)%Nat.gcd (2*r.2) m ≠ (a%m)%Nat.gcd (2*r.2) m := by
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (2*r.2) m)]
    exact h
  apply P53Three.affineAvoid (t:=w) hh
  rw [Nat.mul_assoc 2 r.2 w, show 1+2*r.1+2*(r.2*w)=1+2*(r.1+r.2*w) by omega]
  exact e
def distinctOld (r : Key) : Prop := apart r 1 128 ∧ apart r 4020 4096 ∧ apart r 301 4096 ∧ apart r 841 1024 ∧ apart r 329 1024 ∧ apart r 53 256 ∧ apart r 69 256 ∧ apart r 85 256 ∧ apart r 145 256 ∧ apart r 185 256 ∧ apart r 205 256 ∧ apart r 233 256 ∧ apart r 2633 4096
instance (r : Key) : Decidable (distinctOld r) := by unfold distinctOld; infer_instance
def rowOK (r : Key) : Bool := decide (checkLeaf r (first r) ∧ checkLeaf r (lastP r) ∧ distinctOld r)
theorem block0 : batch0.all rowOK=true := by decide +kernel
theorem block1 : batch1.all rowOK=true := by decide +kernel
theorem block2 : batch2.all rowOK=true := by decide +kernel
theorem block3 : batch3.all rowOK=true := by decide +kernel

theorem table (r : Key) (h : r ∈ keys) :
    checkLeaf r (first r) ∧ checkLeaf r (lastP r) ∧ distinctOld r := by
  have ok : keys.all rowOK=true := by
    simp only [keys,List.all_append,block0,block1,block2,block3,Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp ok r h)
theorem origin (r : Key) (w : Nat) : (src r).at w = org r w := by
  unfold src Prog.at org Exit167.a
  dsimp
  rw [Nat.mul_assoc 12116574790945106558976, Nat.mul_assoc 2 r.2 w]
  omega
theorem port {r : Key} {w : Nat} {p : Prog} (s : checkLeaf r p)
    (get : ∀ i, LiveNow i → ¬Joint1001.Candidate i → i=p.at w →
       NewDown ((src r).at w) i → Transfer i) : Transfer (p.at w) := by
  by_cases ng : Fusion701Pruned.NeighborGuard (p.at w)
  · exact P53Flex.neighborTransfer ng
  by_cases dr : Base0Direct27.Direct (p.at w)
  · exact Base0Direct27.transfer _ dr
  by_cases fv : CollatzResidualBase0Rank0A11Favorable.Removed (p.at w)
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fv
  obtain ⟨hf,hm,hr,hp,hc,hs,price⟩ := s
  have hn : ∀ m n, (m,n) ∈ masks → (p.at w)%m≠n :=
    fun m n mem => P53Three.affineAvoid (t:=w) (of_decide_eq_true (List.all_eq_true.mp hm (m,n) mem))
  have old : WasPending (p.at w) := before (affineFlex _ _ w hf) hn (retain w hr) ng dr fv
  have ho := no_old (r:=0) (w:=w) (p:=p) ⟨by decide,by decide,by omega⟩ hc (.inl hs)
  replace hp := liftOff w hp
  unfold avoid at hp
  rcases hp with ⟨s73,s85,s1107,s167,s105,s273,s5,s17,s1873,s1793,s721,s1855,s1001,s149,s1,s2,s3,s4,s6,s7,s8⟩
  refine get _ ?_ ?_ rfl (AutoRank.sound weights522 ⟨(src r).a,(src r).d,p.a,p.d⟩ price w)
  all_goals clear hs ng dr fv hn hr hm hf price get hc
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

theorem route (r : Key) (w : Nat) (h : r ∈ keys)
    (get : ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
       NewDown (org r w) i → Transfer i) : Transfer (org r w) := by
  have e : (first r).at w=Exit167.b (r.1+r.2*w) := by
    unfold first Prog.at Exit167.b; dsimp; rw [Nat.mul_assoc 12157665459056928801]; omega
  have f : (lastP r).at w=Exit167.c (r.1+r.2*w) := by
    unfold lastP Prog.at Exit167.c; dsimp; rw [Nat.mul_assoc 109418989131512359209]; omega
  apply Exit167.odd
  · rw [← e]
    apply port (table r h).1
    intro i l o hi d
    rw [origin] at d
    exact get i l o (by rw [hi,e]; exact (separation _).1) d
  · rw [← f]
    apply port (table r h).2.1
    intro i l o hi d
    rw [origin] at d
    exact get i l o (by rw [hi,f]; exact (separation _).2) d

theorem priced (r : Key) (w : Nat) (h : r ∈ keys) (ih : Below (org r w)) : Transfer (org r w) :=
  route r w h (fun i l _ _ d => ih i l d)

theorem fresh (r : Key) (w : Nat) (hr : r ∈ keys) : LiveNow (org r w) ∧ ¬Six167.Candidate (org r w) := by
  have f := LR167.fresh (2+81*(1048576*(1+2*(r.1+r.2*w))))
  rw [show LR167.a (2+81*(1048576*(1+2*(r.1+r.2*w))))=org r w by unfold org Exit167.a LR167.a; omega] at f
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := (table r hr).2.2
  refine ⟨f.1,?_⟩
  rintro (((((((o|h)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨k,hk,t,e⟩)
  · exact f.2 o
  · obtain ⟨n,e⟩ := (Full167.parametrization _).mp h
    unfold org Exit167.a at e
    exact sep w h0 (by omega)
  · unfold org Hold167.org Exit167.a at e; exact sep w h1 (by omega)
  · unfold org Odd167.org Exit167.a at e; exact sep w h2 (by omega)
  · unfold org Input167.org Exit167.a at e; exact sep w h3 (by omega)
  · unfold org Relax167.org Exit167.a at e; exact sep w h4 (by omega)
  · unfold org WideOdd167.org Exit167.a at e; exact sep w h5 (by omega)
  · unfold org Six167.org Exit167.a at e
    simp [Six167.keys] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl
    · exact sep w h6 (by omega)
    · exact sep w h7 (by omega)
    · exact sep w h8 (by omega)
    · exact sep w h9 (by omega)
    · exact sep w h10 (by omega)
    · exact sep w h11 (by omega)
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Six167.Candidate i ∧ Candidate i) ↔ Extra i := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact c
  · rintro ⟨r,h,w,rfl⟩
    exact ⟨(fresh r w h).1,(fresh r w h).2,.inr ⟨r,h,w,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl z)))))))))
  · intro f
    apply Six167.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨r,h,w,rfl⟩ := h
      apply route r w h
      intro j live old out _
      apply f j live
      rintro ((((((((prior|u)|v)|p)|q)|d)|e)|x)|y)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl u)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inr v)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr p))))))
      · exact out (.inl (.inl (.inl (.inl (.inr q)))))
      · exact out (.inl (.inl (.inl (.inr d))))
      · exact out (.inl (.inl (.inr e)))
      · exact out (.inl (.inr x))
      · exact out (.inr y)
    · exact f i l (fun z => z.elim o h)
end Var167
