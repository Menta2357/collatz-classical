import K2Cone108
namespace K2Tight
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock VecinosResiduals K2Period K2Band K2Labels K2Rows140
open RebaseJointLast22GuardNo1873 (Delta)
open P53Balance (newRank)
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
def extraRows : List (Nat×Nat) := [(17403,294912),(52219,1769472),(1514572135265484187815,3029143697736276639744),(342289, 463856467968), (2053, 463856467968), (3921, 880602513408), (268033, 60183678025728), (2089, 7247757312), (2587, 463856467968), (2427, 28991029248), (2661, 463856467968), (2593, 463856467968), (2203, 463856467968), (2251, 463856467968), (2347, 463856467968), (2367, 463856467968), (2517, 463856467968), (2521, 463856467968), (2571, 463856467968), (2395, 463856467968), (2557, 463856467968), (2433, 463856467968)]
def excluded : List Nat := [1109,1437,1309,413,1465,1785,105,17,721,1855,1001,149,1021]
def skips (x : Nat) (p : Nat×Nat) := decide (x%Nat.gcd Q p.2 ≠ p.1%Nat.gcd Q p.2)
def test (x : Nat) := (PortNightSeparation.oldRows.all (skips x) && extraRows.all (skips x)) &&
    excluded.all (fun a => decide (x%2048≠a))
def Fine (i : Nat) := test (i%Q)=true
theorem off (i a : Nat) (h : Fine i) (mem : a∈excluded) : i%2048≠a := by
  unfold Fine test at h
  simp only [Bool.and_eq_true] at h
  have b := List.all_eq_true.mp h.2 a mem
  rw [←Nat.mod_mod_of_dvd i (by decide : 2048 ∣ Q)]
  exact of_decide_eq_true b
theorem miss (i : Nat) (h : Fine i) (p : Nat×Nat)
    (mem : p ∈ PortNightSeparation.oldRows ∨ p ∈ extraRows) (v : Nat) : i≠p.1+p.2*v := by
  unfold Fine test at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨l,r'⟩ := h.1
  have b : skips (i%Q) p=true := mem.elim (List.all_eq_true.mp l p) (List.all_eq_true.mp r' p)
  unfold skips at b
  intro e
  apply of_decide_eq_true b
  rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left Q p.2),e,Nat.add_mod,Nat.mul_mod p.2,
    Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right Q p.2)]
  simp
theorem old (i : Nat) (hbmem : Fine i) : ¬Joint1001.Candidate i := by
  have ho : ¬Net15.Removed i := by
    intro hit
    obtain ⟨z,hz,u,eq⟩ := PortNightSeparation.old_in _ hit
    exact miss i hbmem z (.inl hz) u eq
  have s1 := off i 1109 hbmem (by decide)
  have s2 := off i 1437 hbmem (by decide)
  have s3 := off i 1309 hbmem (by decide)
  have s4 := off i 413 hbmem (by decide)
  have s6 := off i 1465 hbmem (by decide)
  have s7 := off i 1785 hbmem (by decide)
  have s105 := off i 105 hbmem (by decide)
  have s17 := off i 17 hbmem (by decide)
  have s721 := off i 721 hbmem (by decide)
  have s1855 := off i 1855 hbmem (by decide)
  have s1001 := off i 1001 hbmem (by decide)
  have s149 := off i 149 hbmem (by decide)
  rintro (prev|uv)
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
                  cases u <;> simp only [Net11.phase] at e <;> first | exact s1 e | exact s2 e | exact s3 e | exact s4 e | exact s6 e | exact s7 e | skip
                  · exact miss i hbmem (17403,294912) (.inr (by decide)) t eq
                  · exact miss i hbmem (52219,1769472) (.inr (by decide)) t eq
                · exact miss i hbmem (342289, 463856467968) (.inr (by decide)) t eq
                · apply s105; rw [eq]; unfold Down273.A; omega
                · exact miss i hbmem (2053, 463856467968) (.inr (by decide)) t eq
              · apply s17; rw [eq]; omega
            · apply s17; rw [eq]; unfold Full2065.a; omega
          · exact miss i hbmem (3921, 880602513408) (.inr (by decide)) t eq
        · exact miss i hbmem (268033, 60183678025728) (.inr (by decide)) t eq
      · apply s721; rw [eq]; unfold No1793.p; omega
    · apply s1855; rw [eq]; unfold No1793.q; omega
  · rcases uv with ⟨t,eq⟩|⟨t,eq⟩
    · apply s1001; rw [eq]; unfold No1855.u; omega
    · apply s149; rw [eq]; unfold No1855.v; omega

theorem gate (i : Nat) (hbmem : Fine i) : ¬Delta i := by
  rintro ((v7|six|nine)|recent)
  · exact off i 1021 hbmem (by decide) (PortV7TerminalWideUnion.candidatePhase _ v7)
  · obtain ⟨p,v,eq⟩ := six
    cases p
    · exact miss i hbmem (2089, 7247757312) (.inr (by decide)) v eq
    · exact miss i hbmem (2587, 463856467968) (.inr (by decide)) v eq
    · exact miss i hbmem (2427, 28991029248) (.inr (by decide)) v eq
    · exact miss i hbmem (2661, 463856467968) (.inr (by decide)) v eq
    · exact miss i hbmem (2593, 463856467968) (.inr (by decide)) v eq
    · exact miss i hbmem (2203, 463856467968) (.inr (by decide)) v eq
  · obtain ⟨p,v,eq⟩ := nine
    cases p
    · exact miss i hbmem (2251, 463856467968) (.inr (by decide)) v eq
    · exact miss i hbmem (2347, 463856467968) (.inr (by decide)) v eq
    · exact miss i hbmem (2367, 463856467968) (.inr (by decide)) v eq
    · exact miss i hbmem (2517, 463856467968) (.inr (by decide)) v eq
    · exact miss i hbmem (2521, 463856467968) (.inr (by decide)) v eq
    · exact miss i hbmem (2571, 463856467968) (.inr (by decide)) v eq
    · exact miss i hbmem (2395, 463856467968) (.inr (by decide)) v eq
    · exact miss i hbmem (2557, 463856467968) (.inr (by decide)) v eq
    · exact miss i hbmem (2433, 463856467968) (.inr (by decide)) v eq
  · rcases recent with ((⟨v,_,e⟩|⟨v,e⟩)|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩)|⟨v,_,e⟩
    all_goals apply off i 1021 hbmem (by decide)
    all_goals rw [e]
    all_goals simp only [JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3,
      JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54,
      JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118,
      JointGate92V7Last22Guard.edge22]
    all_goals omega
theorem fresh (i : Nat) (hbmem : Fine i) (away : i%27≠3) : ¬K17FirstTwo.Candidate i := by
  rintro (((((c|j)|j|j)|delta)|e)|extra)
  · rcases LTwoK17.splitAll c with x|x
    · exact old i hbmem x
    · apply away
      rw [←Nat.mod_mod_of_dvd i (by decide : 27∣1594323),LTwoK17.residue x]
  · exact off i 1021 hbmem (by decide) (LTwoK17.phaseJ j)
  · obtain ⟨v,e⟩ := j
    apply off i 1021 hbmem (by decide); rw [e]; unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad; omega
  · obtain ⟨v,_,e⟩ := j
    apply off i 1021 hbmem (by decide); rw [e]; unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad; omega
  · exact gate i hbmem delta
  · rcases e with ⟨t,eq,_⟩|⟨t,eq,_⟩
    all_goals exact miss i hbmem (1514572135265484187815,3029143697736276639744) (.inr (by decide)) t eq
  · rcases extra with (⟨n,e⟩|⟨n,e⟩|⟨n,e,_⟩|⟨n,e⟩)|⟨n,e⟩
    · exact miss i hbmem (1514572135265484187815,3029143697736276639744) (.inr (by decide)) (PartitionK17.vt n) e
    · exact miss i hbmem (1514572135265484187815,3029143697736276639744) (.inr (by decide)) (XHK17.ht n) e
    · exact miss i hbmem (1514572135265484187815,3029143697736276639744) (.inr (by decide)) (PortXHK17.mt n) e
    · exact miss i hbmem (1514572135265484187815,3029143697736276639744) (.inr (by decide)) (FiveXHK17.ft n) e
    · exact miss i hbmem (1514572135265484187815,3029143697736276639744) (.inr (by decide)) (Early146.mt n) e

end K2Tight
namespace K2Cone10
open K2Cone108 K2Period K2Origin112 CentralBridge CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 8192

theorem nd163 (j : Nat) (hj : j%65536=30387) : ¬Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,entry,odd',ph⟩
  apply bad h c (s+1) entry odd' ph
  clear entry odd' ph
  right; right
  cases pre <;> omega
theorem fresh163 (z : Nat) : LiveNow (J 163 z) ∧ ¬K17FirstTwo.Candidate (J 163 z) := by
  have e := residue 163 8919027255694423731 (by decide +kernel) (by decide +kernel) z
  have r : J 163 z%65536=30387 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ Q),e]
  refine ⟨admission e (by decide +kernel) (by decide +kernel) (nd163 _ r),K2Fine.fresh _ ?_⟩
  unfold K2Fine.Fine
  rw [e]
  decide +kernel
theorem price163 : Cost 163 := cost 163 (by decide +kernel) (by decide +kernel)
theorem pay163 : Conditional 163 := give 163 fresh163 price163

theorem nd309 (j : Nat) (hj : j%65536=4775) : ¬Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,entry,odd',ph⟩
  apply bad h c (s+1) entry odd' ph
  clear entry odd' ph
  left
  cases pre <;> omega
theorem fresh309 (z : Nat) : LiveNow (J 309 z) ∧ ¬K17FirstTwo.Candidate (J 309 z) := by
  have e := residue 309 428903039841376015015 (by decide +kernel) (by decide +kernel) z
  have r : J 309 z%65536=4775 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ Q),e]
  refine ⟨admission e (by decide +kernel) (by decide +kernel) (nd309 _ r),K2Fine.fresh _ ?_⟩
  unfold K2Fine.Fine
  rw [e]
  decide +kernel
theorem price309 : Cost 309 := cost 309 (by decide +kernel) (by decide +kernel)
theorem pay309 : Conditional 309 := give 309 fresh309 price309

theorem nd636 (j : Nat) (hj : j%65536=30291) : ¬Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,entry,odd',ph⟩
  apply bad h c (s+1) entry odd' ph
  clear entry odd' ph
  left
  cases pre <;> omega
theorem fresh636 (z : Nat) : LiveNow (J 636 z) ∧ ¬K17FirstTwo.Candidate (J 636 z) := by
  have e := residue 636 133741600744129787475 (by decide +kernel) (by decide +kernel) z
  have r : J 636 z%65536=30291 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ Q),e]
  refine ⟨admission e (by decide +kernel) (by decide +kernel) (nd636 _ r),K2Fine.fresh _ ?_⟩
  unfold K2Fine.Fine
  rw [e]
  decide +kernel
theorem price636 : Cost 636 := cost 636 (by decide +kernel) (by decide +kernel)
theorem pay636 : Conditional 636 := give 636 fresh636 price636

theorem nd691 (j : Nat) (hj : j%65536=63135) : ¬Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,entry,odd',ph⟩
  apply bad h c (s+1) entry odd' ph
  clear entry odd' ph
  right; left
  cases pre <;> omega
theorem fresh691 (z : Nat) : LiveNow (J 691 z) ∧ ¬K17FirstTwo.Candidate (J 691 z) := by
  have e := residue 691 472464578995219920543 (by decide +kernel) (by decide +kernel) z
  have r : J 691 z%65536=63135 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ Q),e]
  refine ⟨admission e (by decide +kernel) (by decide +kernel) (nd691 _ r),K2Fine.fresh _ ?_⟩
  unfold K2Fine.Fine
  rw [e]
  decide +kernel
theorem price691 : Cost 691 := cost 691 (by decide +kernel) (by decide +kernel)
theorem pay691 : Conditional 691 := give 691 fresh691 price691

theorem nd710 (j : Nat) (hj : j%65536=1491) : ¬Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,entry,odd',ph⟩
  apply bad h c (s+1) entry odd' ph
  clear entry odd' ph
  left
  cases pre <;> omega
theorem fresh710 (z : Nat) : LiveNow (J 710 z) ∧ ¬K17FirstTwo.Candidate (J 710 z) := by
  have e := residue 710 96341339491193587155 (by decide +kernel) (by decide +kernel) z
  have r : J 710 z%65536=1491 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ Q),e]
  refine ⟨admission e (by decide +kernel) (by decide +kernel) (nd710 _ r),K2Fine.fresh _ ?_⟩
  unfold K2Fine.Fine
  rw [e]
  decide +kernel
theorem price710 : Cost 710 := cost 710 (by decide +kernel) (by decide +kernel)
theorem pay710 : Conditional 710 := give 710 fresh710 price710

theorem nd719 (j : Nat) (hj : j%65536=19323) : ¬Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,entry,odd',ph⟩
  apply bad h c (s+1) entry odd' ph
  clear entry odd' ph
  right; left
  cases pre <;> omega
theorem fresh719 (z : Nat) : LiveNow (J 719 z) ∧ ¬K17FirstTwo.Candidate (J 719 z) := by
  have e := residue 719 364926674644119079803 (by decide +kernel) (by decide +kernel) z
  have r : J 719 z%65536=19323 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ Q),e]
  refine ⟨admission e (by decide +kernel) (by decide +kernel) (nd719 _ r),K2Fine.fresh _ ?_⟩
  unfold K2Fine.Fine
  rw [e]
  decide +kernel
theorem price719 : Cost 719 := cost 719 (by decide +kernel) (by decide +kernel)
theorem pay719 : Conditional 719 := give 719 fresh719 price719

theorem nd797 (j : Nat) (hj : j%65536=61855) : ¬Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,entry,odd',ph⟩
  apply bad h c (s+1) entry odd' ph
  clear entry odd' ph
  left
  cases pre <;> omega
theorem fresh797 (z : Nat) : LiveNow (J 797 z) ∧ ¬K17FirstTwo.Candidate (J 797 z) := by
  have e := residue 797 386728878189709947295 (by decide +kernel) (by decide +kernel) z
  have r : J 797 z%65536=61855 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ Q),e]
  refine ⟨admission e (by decide +kernel) (by decide +kernel) (nd797 _ r),K2Fine.fresh _ ?_⟩
  unfold K2Fine.Fine
  rw [e]
  decide +kernel
theorem price797 : Cost 797 := cost 797 (by decide +kernel) (by decide +kernel)
theorem pay797 : Conditional 797 := give 797 fresh797 price797

theorem nd85 (j : Nat) (hj : j%65536=39931) : ¬Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,entry,odd',ph⟩
  apply bad h c (s+1) entry odd' ph
  clear entry odd' ph
  left
  cases pre <;> omega
theorem fresh85 (z : Nat) : LiveNow (J 85 z) ∧ ¬K17FirstTwo.Candidate (J 85 z) := by
  have e := residue 85 145255253283629603835 (by decide +kernel) (by decide +kernel) z
  have r : J 85 z%65536=39931 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ Q),e]
  refine ⟨admission e (by decide +kernel) (by decide +kernel) (nd85 _ r),K2Tight.fresh _ ?_ ?_⟩
  · unfold K2Tight.Fine
    rw [e]
    decide +kernel
  · rw [←Nat.mod_mod_of_dvd _ (by decide : 27 ∣ Q),e]
    decide +kernel
theorem price85 : Cost 85 := cost 85 (by decide +kernel) (by decide +kernel)
theorem pay85 : Conditional 85 := give 85 fresh85 price85

theorem nd810 (j : Nat) (hj : j%65536=37031) : ¬Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,entry,odd',ph⟩
  apply bad h c (s+1) entry odd' ph
  clear entry odd' ph
  right; right
  cases pre <;> omega
theorem fresh810 (z : Nat) : LiveNow (J 810 z) ∧ ¬K17FirstTwo.Candidate (J 810 z) := by
  have e := residue 810 404203232946604445863 (by decide +kernel) (by decide +kernel) z
  have r : J 810 z%65536=37031 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ Q),e]
  refine ⟨admission e (by decide +kernel) (by decide +kernel) (nd810 _ r),K2Tight.fresh _ ?_ ?_⟩
  · unfold K2Tight.Fine
    rw [e]
    decide +kernel
  · rw [←Nat.mod_mod_of_dvd _ (by decide : 27 ∣ Q),e]
    decide +kernel
theorem price810 : Cost 810 := cost 810 (by decide +kernel) (by decide +kernel)
theorem pay810 : Conditional 810 := give 810 fresh810 price810

def rows : List Nat := [108, 163, 309, 636, 691, 710, 719, 797, 85, 810]
theorem ten : rows.Nodup ∧ rows.length=10 ∧ rows.all (fun n => decide (n∈K2Pending112.T))=true := by
  decide +kernel
theorem allTen (n : Nat) (h : n∈rows) :
    (∀ z, LiveNow (J n z) ∧ ¬K17FirstTwo.Candidate (J n z)) ∧ Cost n ∧ Conditional n := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨fresh108,price108,pay108⟩
  · exact ⟨fresh163,price163,pay163⟩
  · exact ⟨fresh309,price309,pay309⟩
  · exact ⟨fresh636,price636,pay636⟩
  · exact ⟨fresh691,price691,pay691⟩
  · exact ⟨fresh710,price710,pay710⟩
  · exact ⟨fresh719,price719,pay719⟩
  · exact ⟨fresh797,price797,pay797⟩
  · exact ⟨fresh85,price85,pay85⟩
  · exact ⟨fresh810,price810,pay810⟩

theorem transfer (C : Nat → Prop) (phase : ∀j,C j → j%2048=1137)
    (rem : Rest (fun j => K2Golden149.Updated j ∨ C j)) (i z : Nat)
    (root : Root i z) (ih : Below C i) (n : Nat) (h : n∈rows) :
    Transfer (NexoMatch42.label NexoBase43.v n z) :=
  (allTen n h).2.2 C phase rem i z root ih
end K2Cone10
