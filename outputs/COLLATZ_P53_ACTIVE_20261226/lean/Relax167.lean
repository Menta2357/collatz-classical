import Input167
namespace Relax167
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



def org (w : Nat) := Exit167.a (329+1024*w)
def b (w : Nat) := 1999935968158549087143+6224724715037147546112*w
def c (w : Nat) := 17999423713426941784293+56022522435334327915008*w
def Extra (i : Nat) := ∃ w, i=org w
def Union (i : Nat) := Input167.Union i ∨ Extra i
def Candidate (i : Nat) := Input167.Candidate i ∨ Extra i

theorem phases (w : Nat) : org w%2048=167 ∧ b w%512=423 ∧ c w%512=229 := by
  unfold org Exit167.a b c; omega
theorem selection (t : Nat) : Exit167.b t % 512=423 ↔ ∃ w, t=164+512*w := by
  constructor
  · intro h
    have e := congrArg (fun n : Nat => (481*n)%512) h
    dsimp only at e
    rw [Nat.mul_mod_mod,Exit167.b,Nat.mul_add,←Nat.mul_assoc,
        Nat.add_mod, Nat.mul_mod (481*12157665459056928801) t] at e
    change (35 + 1*(t%512)%512)%512=199 at e
    simp only [Nat.one_mul,Nat.mod_mod] at e
    exact ⟨t/512,by omega⟩
  · rintro ⟨w,rfl⟩
    unfold Exit167.b
    omega
theorem unionResidue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with f|⟨w,rfl⟩
  · exact Input167.unionResidue f
  · unfold org Exit167.a; omega
theorem separation (w : Nat) : ¬Union (b w) ∧ ¬Union (c w) ∧
    ¬Union (Input167.b w) ∧ ¬Union (Input167.c w) ∧ ¬Union (Odd167.b w) ∧ ¬Union (Odd167.c w) ∧ ¬Union (Hold167.leaf w) ∧ ¬Union (Full167.a (Full167.idx w)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro h <;> have e := unionResidue h
  · unfold b at e; omega
  · unfold c at e; omega
  · unfold Input167.b at e; omega
  · unfold Input167.c at e; omega
  · unfold Odd167.b at e; omega
  · unfold Odd167.c at e; omega
  · unfold Hold167.leaf at e; omega
  · unfold Full167.a Full167.idx at e; omega
theorem cost (w : Nat) : NewDown (org w) (b w) ∧ NewDown (org w) (c w) := by
  rw [show org w=3986353106507337403771047+12407372585927789116391424*w by
        unfold org Exit167.a; omega]
  constructor
  · exact AutoRank.sound weights522 ⟨3986353106507337403771047,12407372585927789116391424,
      1999935968158549087143,6224724715037147546112⟩ (by decide +kernel) w
  · exact AutoRank.sound weights522 ⟨3986353106507337403771047,12407372585927789116391424,
      17999423713426941784293,56022522435334327915008⟩ (by decide +kernel) w
private theorem after {i : Nat} (ho : ¬Net15.Removed i) (hp : i%512=423 ∨ i%512=229) : ¬Joint1001.Candidate i := by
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
                  · change i=Net11.target p v at eq
                    rw [eq,← Nat.mod_mod_of_dvd _ (show 512 ∣ 2048 by decide),Net11.target_phase] at hp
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



def progb : Prog := ⟨1999935968158549087143,6224724715037147546112⟩
theorem gateb (w : Nat) : Transfer (b w) ∨ (LiveNow (b w) ∧ ¬Joint1001.Candidate (b w)) := by
  by_cases ng : Fusion701Pruned.NeighborGuard (b w)
  · exact .inl (P53Flex.neighborTransfer ng)
  by_cases dr : Base0Direct27.Direct (b w)
  · exact .inl (Base0Direct27.transfer _ dr)
  by_cases fv : CollatzResidualBase0Rank0A11Favorable.Removed (b w)
  · exact .inl (CollatzResidualBase0Rank0A11Favorable.transferRemoved fv)
  have old : WasPending (b w) := by
    have hf : AffineFlex progb.a progb.d := by decide +kernel
    have hm : masks.all (fun z => decide (progb.a%Nat.gcd progb.d z.1 ≠ z.2%Nat.gcd progb.d z.1))=true := by decide +kernel
    exact before (affineFlex _ _ w hf)
      (fun m n mem => P53Three.affineAvoid (t:=w) (of_decide_eq_true (List.all_eq_true.mp hm (m,n) mem)))
      (retain w (by decide +kernel)) ng dr fv
  have ho : ¬Net15.Removed (b w) :=
    no_old (r:=0) (p:=progb) (w:=w) ⟨by decide,by decide,by omega⟩ (by decide +kernel) (.inl (by decide +kernel))
  have ph := (phases w).2.1
  refine .inr ⟨?_,after ho (by omega)⟩
  clear ng dr fv ho
  generalize eqi : b w = i at *
  refine ⟨⟨old,?_,?_⟩,?_⟩
  · rintro (e|e|e)
    · omega
    · have := Phase1107GuardedCandidate.cut_phase _ e; omega
    · exact not85 (by omega) e
  · intro e
    have := Phase1107AfterTriple.on1107 e
    omega
  · rintro ⟨y,_,_,he⟩
    unfold NineCRT.origin NineCRT.idx at he
    omega

def progc : Prog := ⟨17999423713426941784293,56022522435334327915008⟩
theorem gatec (w : Nat) : Transfer (c w) ∨ (LiveNow (c w) ∧ ¬Joint1001.Candidate (c w)) := by
  by_cases ng : Fusion701Pruned.NeighborGuard (c w)
  · exact .inl (P53Flex.neighborTransfer ng)
  by_cases dr : Base0Direct27.Direct (c w)
  · exact .inl (Base0Direct27.transfer _ dr)
  by_cases fv : CollatzResidualBase0Rank0A11Favorable.Removed (c w)
  · exact .inl (CollatzResidualBase0Rank0A11Favorable.transferRemoved fv)
  have old : WasPending (c w) := by
    have hf : AffineFlex progc.a progc.d := by decide +kernel
    have hm : masks.all (fun z => decide (progc.a%Nat.gcd progc.d z.1 ≠ z.2%Nat.gcd progc.d z.1))=true := by decide +kernel
    exact before (affineFlex _ _ w hf)
      (fun m n mem => P53Three.affineAvoid (t:=w) (of_decide_eq_true (List.all_eq_true.mp hm (m,n) mem)))
      (retain w (by decide +kernel)) ng dr fv
  have ho : ¬Net15.Removed (c w) :=
    no_old (r:=0) (p:=progc) (w:=w) ⟨by decide,by decide,by omega⟩ (by decide +kernel) (.inl (by decide +kernel))
  have ph := (phases w).2.2
  refine .inr ⟨?_,after ho (by omega)⟩
  clear ng dr fv ho
  generalize eqi : c w = i at *
  refine ⟨⟨old,?_,?_⟩,?_⟩
  · rintro (e|e|e)
    · omega
    · have := Phase1107GuardedCandidate.cut_phase _ e; omega
    · exact not85 (by omega) e
  · intro e
    have := Phase1107AfterTriple.on1107 e
    omega
  · rintro ⟨y,_,_,he⟩
    unfold NineCRT.origin NineCRT.idx at he
    omega


theorem route (w : Nat) (get : ∀ j, LiveNow j → ¬Joint1001.Candidate j → ¬Union j →
    NewDown (org w) j → Transfer j) : Transfer (org w) := by
  have hb : Transfer (b w) := (gateb w).elim id (fun h => get _ h.1 h.2 (separation w).1 (cost w).1)
  have hc : Transfer (c w) := (gatec w).elim id (fun h => get _ h.1 h.2 (separation w).2.1 (cost w).2)
  rw [show org w=Exit167.a (1+2*(164+512*w)) by unfold org; congr 1; omega]
  apply Exit167.odd
  · rw [show Exit167.b (164+512*w)=b w by unfold Exit167.b b; omega]
    exact hb
  · rw [show Exit167.c (164+512*w)=c w by unfold Exit167.c c; omega]
    exact hc
theorem priced (w : Nat) (ih : Below (org w)) : Transfer (org w) :=
  route w (fun j l _ _ down => ih j l down)
theorem fresh (w : Nat) : LiveNow (org w) ∧ ¬Input167.Candidate (org w) := by
  have f := LR167.fresh (2+81*(1048576*(329+1024*w)))
  rw [show LR167.a (2+81*(1048576*(329+1024*w)))=org w by unfold org Exit167.a LR167.a; omega] at f
  refine ⟨f.1,?_⟩
  rintro ((((o|h)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)
  · exact f.2 o
  · obtain ⟨n,e⟩ := (Full167.parametrization _).mp h
    unfold org Exit167.a at e
    omega
  · unfold org Hold167.org Exit167.a at e
    omega
  · unfold org Odd167.org Exit167.a at e
    omega
  · unfold org Input167.org Exit167.a at e
    omega
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Input167.Candidate i ∧ Candidate i) ↔ Extra i := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact c
  · rintro ⟨w,rfl⟩
    exact ⟨(fresh w).1,(fresh w).2,.inr ⟨w,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl z))))))
  · intro f
    apply Input167.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,rfl⟩ := h
      apply route w
      intro j live old out _
      apply f j live
      rintro (((((prior|u)|v)|p)|q)|e)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl u))))
      · exact out (.inl (.inl (.inl (.inr v))))
      · exact out (.inl (.inl (.inr p)))
      · exact out (.inl (.inr q))
      · exact out (.inr e)
    · exact f i l (fun z => z.elim o h)

theorem relaxed (t : Nat) : Exit167.b t % 256 = 167 ↔ ∃ w, t=164+256*w := by
  rw [show (Exit167.b t%256=167) ↔ (Exit167.b t%512=167 ∨ Exit167.b t%512=423) by omega,
      Input167.selection,selection]
  constructor
  · rintro (⟨w,rfl⟩|⟨w,rfl⟩)
    · exact ⟨2*w+1,by omega⟩
    · exact ⟨2*w,by omega⟩
  · rintro ⟨w,rfl⟩
    by_cases h : w%2=0
    · exact .inr ⟨w/2,by omega⟩
    · exact .inl ⟨w/2,by omega⟩
theorem combined (i : Nat) : (Input167.Extra i ∨ Extra i) ↔ ∃ w, i=Exit167.a (329+512*w) := by
  constructor
  · rintro (⟨w,rfl⟩|⟨w,rfl⟩)
    · exact ⟨2*w+1,by unfold Input167.org; congr 1; omega⟩
    · exact ⟨2*w,by unfold org; congr 1; omega⟩
  · rintro ⟨w,rfl⟩
    by_cases h : w%2=0
    · exact .inr ⟨w/2,by unfold org; congr 1; omega⟩
    · exact .inl ⟨w/2,by unfold Input167.org; congr 1; omega⟩
theorem combinedPriced (t : Nat) (h : Exit167.b t % 256=167)
    (ih : Below (Exit167.a (1+2*t))) : Transfer (Exit167.a (1+2*t)) := by
  obtain ⟨w,rfl⟩ := (relaxed t).mp h
  have hh : Input167.Extra (Exit167.a (1+2*(164+256*w))) ∨ Extra (Exit167.a (1+2*(164+256*w))) :=
    (combined _).mpr ⟨w,by congr 1; omega⟩
  generalize eqi : Exit167.a (1+2*(164+256*w))=i at *
  rcases hh with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact Input167.priced n ih
  · exact priced n ih
end Relax167
