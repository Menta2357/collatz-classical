import K2Band
namespace K2Fine
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock VecinosResiduals K2Period K2Band K2Labels K2Rows140
open RebaseJointLast22GuardNo1873 (Delta)
open P53Balance (newRank)
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
def extraRows : List (Nat×Nat) := [(342289, 463856467968), (2053, 463856467968), (3921, 880602513408), (268033, 60183678025728), (2089, 7247757312), (2587, 463856467968), (2427, 28991029248), (2661, 463856467968), (2593, 463856467968), (2203, 463856467968), (2251, 463856467968), (2347, 463856467968), (2367, 463856467968), (2517, 463856467968), (2521, 463856467968), (2571, 463856467968), (2395, 463856467968), (2557, 463856467968), (2433, 463856467968)]
def excluded : List Nat := [1109,1437,1309,413,1465,1785,1019,105,17,721,1855,1001,149,1021,167]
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
  have s8 := off i 1019 hbmem (by decide)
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
                  cases u <;> simp only [Net11.phase] at e <;> first | exact s1 e | exact s2 e | exact s3 e | exact s4 e | exact s6 e | exact s7 e | exact s8 e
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
theorem fresh (i : Nat) (hbmem : Fine i) : ¬K17FirstTwo.Candidate i := by
  rintro (((((c|j)|j|j)|delta)|e)|extra)
  · rcases LTwoK17.splitAll c with x|x
    · exact old i hbmem x
    · exact off i 167 hbmem (by decide) (LTwoK17.phaseAll x)
  · exact off i 1021 hbmem (by decide) (LTwoK17.phaseJ j)
  · obtain ⟨v,e⟩ := j
    apply off i 1021 hbmem (by decide); rw [e]; unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad; omega
  · obtain ⟨v,_,e⟩ := j
    apply off i 1021 hbmem (by decide); rw [e]; unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad; omega
  · exact gate i hbmem delta
  · exact off i 167 hbmem (by decide) (JointK17.phase e)
  · unfold K17FirstTwo.Extra K17FirstTwo.First at extra
    rcases extra with (v|x|p|f)|e
    · exact off i 167 hbmem (by decide) (V16K17.phase v)
    · exact off i 167 hbmem (by decide) (XHK17.phase x)
    · exact off i 167 hbmem (by decide) (PortXHK17.phase p)
    · exact off i 167 hbmem (by decide) (FiveXHK17.phase f)
    · obtain ⟨m,e⟩ := e
      apply off i 167 hbmem (by decide); rw [e]; unfold PartitionK17.org InputK17.org; omega


def Solved (s : Row) := ∀ z,
    (R370O2Band85.Updated (s.j z) ↔ R370ReserveShiftedSeedActive.Updated (s.j z)) ∧
    ∀ C : Nat → Prop, (∀ i, C i → i%2048=1137) → K2Gate.Extra C →
    ∀ origin, 9*origin+7=2^(m0+L*z) →
    (∀ j, LiveNow j → C j → newRank j < newRank origin → Transfer j) → Transfer (s.j z)
theorem solve (s : Row) (net : Bool) (ad : K2LiveBook.Admitted s net) (rd : Ready s)
    (ok : net=true ∨ test s.residue=true) : Solved s := by
  intro z
  refine ⟨trim _ (rd z).1,?_⟩
  intro C hc rem origin root ih
  have pr := (rd z).2 origin root
  unfold P53Balance.NewDown at pr
  obtain ⟨_,eq,li,_,cn⟩ := ad z
  apply cone C hc rem origin ih _ li _ (by omega)
  rcases ok with t|t
  · exact fun hit => cn t (k17sub _ hit)
  · apply fresh
    unfold Fine
    rw [eq]
    exact t
theorem done3 : Solved row3 :=
  solve row3 _ live3 ready3 (.inl rfl)
theorem done9 : Solved row9 :=
  fun z => ⟨trim _ (ready9 z).1, fun _ _ _ _ _ _ => pay9 z⟩
theorem done13 : Solved row13 :=
  fun z => ⟨trim _ (ready13 z).1, fun _ _ _ _ _ _ => pay13 z⟩
theorem done18 : Solved row18 :=
  solve row18 _ live18 ready18 (.inl rfl)
theorem done22 : Solved row22 :=
  fun z => ⟨trim _ (ready22 z).1, fun _ _ _ _ _ _ => pay22 z⟩
theorem done24 : Solved row24 :=
  fun z => ⟨trim _ (ready24 z).1, fun _ _ _ _ _ _ => pay24 z⟩
theorem done28 : Solved row28 :=
  fun z => ⟨trim _ (ready28 z).1, fun _ _ _ _ _ _ => pay28 z⟩
theorem done33 : Solved row33 :=
  solve row33 _ live33 ready33 (.inl rfl)
theorem done38 : Solved row38 :=
  solve row38 _ live38 ready38 (.inl rfl)
theorem done48 : Solved row48 :=
  fun z => ⟨trim _ (ready48 z).1, fun _ _ _ _ _ _ => pay48 z⟩
theorem done61 : Solved row61 :=
  solve row61 _ live61 ready61 (.inl rfl)
theorem done64 : Solved row64 :=
  solve row64 _ live64 ready64 (.inl rfl)
theorem done67 : Solved row67 :=
  solve row67 _ live67 ready67 (.inl rfl)
theorem done78 : Solved row78 :=
  solve row78 _ live78 ready78 (.inl rfl)
theorem done87 : Solved row87 :=
  solve row87 _ live87 ready87 (.inl rfl)
theorem done90 : Solved row90 :=
  solve row90 _ live90 ready90 (.inl rfl)
theorem done93 : Solved row93 :=
  solve row93 _ live93 ready93 (.inl rfl)
theorem done113 : Solved row113 :=
  fun z => ⟨trim _ (ready113 z).1, fun _ _ _ _ _ _ => pay113 z⟩
theorem done125 : Solved row125 :=
  solve row125 _ live125 ready125 (.inl rfl)
theorem done126 : Solved row126 :=
  solve row126 _ live126 ready126 (.inl rfl)
theorem done136 : Solved row136 :=
  solve row136 _ live136 ready136 (.inl rfl)
theorem done147 : Solved row147 :=
  fun z => ⟨trim _ (ready147 z).1, fun _ _ _ _ _ _ => pay147 z⟩
theorem done157 : Solved row157 :=
  fun z => ⟨trim _ (ready157 z).1, fun _ _ _ _ _ _ => pay157 z⟩
theorem done165 : Solved row165 :=
  solve row165 _ live165 ready165 (.inl rfl)
theorem done167 : Solved row167 :=
  solve row167 _ live167 ready167 (.inl rfl)
theorem done170 : Solved row170 :=
  solve row170 _ live170 ready170 (.inl rfl)
theorem done181 : Solved row181 :=
  solve row181 _ live181 ready181 (.inr (by decide +kernel))
theorem done183 : Solved row183 :=
  solve row183 _ live183 ready183 (.inr (by decide +kernel))
theorem done184 : Solved row184 :=
  solve row184 _ live184 ready184 (.inl rfl)
theorem done189 : Solved row189 :=
  solve row189 _ live189 ready189 (.inl rfl)
theorem done201 : Solved row201 :=
  solve row201 _ live201 ready201 (.inl rfl)
theorem done231 : Solved row231 :=
  fun z => ⟨trim _ (ready231 z).1, fun _ _ _ _ _ _ => pay231 z⟩
theorem done238 : Solved row238 :=
  fun z => ⟨trim _ (ready238 z).1, fun _ _ _ _ _ _ => pay238 z⟩
theorem done248 : Solved row248 :=
  solve row248 _ live248 ready248 (.inl rfl)
theorem done250 : Solved row250 :=
  solve row250 _ live250 ready250 (.inl rfl)
theorem done251 : Solved row251 :=
  solve row251 _ live251 ready251 (.inl rfl)
theorem done255 : Solved row255 :=
  solve row255 _ live255 ready255 (.inl rfl)
theorem done268 : Solved row268 :=
  solve row268 _ live268 ready268 (.inr (by decide +kernel))
theorem done270 : Solved row270 :=
  fun z => ⟨trim _ (ready270 z).1, fun _ _ _ _ _ _ => pay270 z⟩
theorem done272 : Solved row272 :=
  fun z => ⟨trim _ (ready272 z).1, fun _ _ _ _ _ _ => pay272 z⟩
theorem done282 : Solved row282 :=
  solve row282 _ live282 ready282 (.inl rfl)
theorem done292 : Solved row292 :=
  solve row292 _ live292 ready292 (.inl rfl)
theorem done295 : Solved row295 :=
  solve row295 _ live295 ready295 (.inl rfl)
theorem done304 : Solved row304 :=
  fun z => ⟨trim _ (ready304 z).1, fun _ _ _ _ _ _ => pay304 z⟩
theorem done307 : Solved row307 :=
  fun z => ⟨trim _ (ready307 z).1, fun _ _ _ _ _ _ => pay307 z⟩
theorem done310 : Solved row310 :=
  solve row310 _ live310 ready310 (.inl rfl)
theorem done313 : Solved row313 :=
  solve row313 _ live313 ready313 (.inl rfl)
theorem done318 : Solved row318 :=
  solve row318 _ live318 ready318 (.inl rfl)
theorem done325 : Solved row325 :=
  solve row325 _ live325 ready325 (.inr (by decide +kernel))
theorem done332 : Solved row332 :=
  solve row332 _ live332 ready332 (.inl rfl)
theorem done335 : Solved row335 :=
  solve row335 _ live335 ready335 (.inl rfl)
theorem done338 : Solved row338 :=
  solve row338 _ live338 ready338 (.inl rfl)
theorem done341 : Solved row341 :=
  solve row341 _ live341 ready341 (.inl rfl)
theorem done349 : Solved row349 :=
  solve row349 _ live349 ready349 (.inl rfl)
theorem done354 : Solved row354 :=
  fun z => ⟨trim _ (ready354 z).1, fun _ _ _ _ _ _ => pay354 z⟩
theorem done357 : Solved row357 :=
  solve row357 _ live357 ready357 (.inl rfl)
theorem done361 : Solved row361 :=
  fun z => ⟨trim _ (ready361 z).1, fun _ _ _ _ _ _ => pay361 z⟩
theorem done363 : Solved row363 :=
  fun z => ⟨trim _ (ready363 z).1, fun _ _ _ _ _ _ => pay363 z⟩
theorem done369 : Solved row369 :=
  solve row369 _ live369 ready369 (.inr (by decide +kernel))
theorem done371 : Solved row371 :=
  solve row371 _ live371 ready371 (.inr (by decide +kernel))
theorem done380 : Solved row380 :=
  solve row380 _ live380 ready380 (.inl rfl)
theorem done389 : Solved row389 :=
  solve row389 _ live389 ready389 (.inl rfl)
theorem done395 : Solved row395 :=
  solve row395 _ live395 ready395 (.inl rfl)
theorem done402 : Solved row402 :=
  solve row402 _ live402 ready402 (.inl rfl)
theorem done410 : Solved row410 :=
  solve row410 _ live410 ready410 (.inl rfl)
theorem done424 : Solved row424 :=
  fun z => ⟨trim _ (ready424 z).1, fun _ _ _ _ _ _ => pay424 z⟩
theorem done437 : Solved row437 :=
  solve row437 _ live437 ready437 (.inl rfl)
theorem done440 : Solved row440 :=
  solve row440 _ live440 ready440 (.inl rfl)
theorem done441 : Solved row441 :=
  solve row441 _ live441 ready441 (.inl rfl)
theorem done443 : Solved row443 :=
  solve row443 _ live443 ready443 (.inl rfl)
theorem done454 : Solved row454 :=
  solve row454 _ live454 ready454 (.inl rfl)
theorem done459 : Solved row459 :=
  solve row459 _ live459 ready459 (.inr (by decide +kernel))
theorem done460 : Solved row460 :=
  fun z => ⟨trim _ (ready460 z).1, fun _ _ _ _ _ _ => pay460 z⟩
theorem done463 : Solved row463 :=
  fun z => ⟨trim _ (ready463 z).1, fun _ _ _ _ _ _ => pay463 z⟩
theorem done466 : Solved row466 :=
  solve row466 _ live466 ready466 (.inl rfl)
theorem done471 : Solved row471 :=
  solve row471 _ live471 ready471 (.inr (by decide +kernel))
theorem done473 : Solved row473 :=
  solve row473 _ live473 ready473 (.inl rfl)
theorem done479 : Solved row479 :=
  solve row479 _ live479 ready479 (.inl rfl)
theorem done481 : Solved row481 :=
  solve row481 _ live481 ready481 (.inl rfl)
theorem done482 : Solved row482 :=
  solve row482 _ live482 ready482 (.inl rfl)
theorem done483 : Solved row483 :=
  solve row483 _ live483 ready483 (.inl rfl)
theorem done491 : Solved row491 :=
  solve row491 _ live491 ready491 (.inr (by decide +kernel))
theorem done502 : Solved row502 :=
  fun z => ⟨trim _ (ready502 z).1, fun _ _ _ _ _ _ => pay502 z⟩
theorem done507 : Solved row507 :=
  fun z => ⟨trim _ (ready507 z).1, fun _ _ _ _ _ _ => pay507 z⟩
theorem done510 : Solved row510 :=
  solve row510 _ live510 ready510 (.inr (by decide +kernel))
theorem done515 : Solved row515 :=
  solve row515 _ live515 ready515 (.inr (by decide +kernel))
theorem done521 : Solved row521 :=
  solve row521 _ live521 ready521 (.inl rfl)
theorem done522 : Solved row522 :=
  solve row522 _ live522 ready522 (.inl rfl)
theorem done525 : Solved row525 :=
  fun z => ⟨trim _ (ready525 z).1, fun _ _ _ _ _ _ => pay525 z⟩
theorem done526 : Solved row526 :=
  fun z => ⟨trim _ (ready526 z).1, fun _ _ _ _ _ _ => pay526 z⟩
theorem done528 : Solved row528 :=
  fun z => ⟨trim _ (ready528 z).1, fun _ _ _ _ _ _ => pay528 z⟩
theorem done541 : Solved row541 :=
  solve row541 _ live541 ready541 (.inl rfl)
theorem done550 : Solved row550 :=
  fun z => ⟨trim _ (ready550 z).1, fun _ _ _ _ _ _ => pay550 z⟩
theorem done556 : Solved row556 :=
  solve row556 _ live556 ready556 (.inl rfl)
theorem done568 : Solved row568 :=
  solve row568 _ live568 ready568 (.inl rfl)
theorem done575 : Solved row575 :=
  fun z => ⟨trim _ (ready575 z).1, fun _ _ _ _ _ _ => pay575 z⟩
theorem done591 : Solved row591 :=
  solve row591 _ live591 ready591 (.inl rfl)
theorem done602 : Solved row602 :=
  solve row602 _ live602 ready602 (.inl rfl)
theorem done603 : Solved row603 :=
  solve row603 _ live603 ready603 (.inl rfl)
theorem done611 : Solved row611 :=
  solve row611 _ live611 ready611 (.inl rfl)
theorem done614 : Solved row614 :=
  solve row614 _ live614 ready614 (.inl rfl)
theorem done623 : Solved row623 :=
  solve row623 _ live623 ready623 (.inl rfl)
theorem done626 : Solved row626 :=
  solve row626 _ live626 ready626 (.inl rfl)
theorem done627 : Solved row627 :=
  solve row627 _ live627 ready627 (.inl rfl)
theorem done630 : Solved row630 :=
  solve row630 _ live630 ready630 (.inl rfl)
theorem done646 : Solved row646 :=
  solve row646 _ live646 ready646 (.inl rfl)
theorem done650 : Solved row650 :=
  solve row650 _ live650 ready650 (.inl rfl)
theorem done655 : Solved row655 :=
  solve row655 _ live655 ready655 (.inr (by decide +kernel))
theorem done662 : Solved row662 :=
  solve row662 _ live662 ready662 (.inl rfl)
theorem done663 : Solved row663 :=
  solve row663 _ live663 ready663 (.inl rfl)
theorem done676 : Solved row676 :=
  solve row676 _ live676 ready676 (.inr (by decide +kernel))
theorem done680 : Solved row680 :=
  solve row680 _ live680 ready680 (.inl rfl)
theorem done692 : Solved row692 :=
  solve row692 _ live692 ready692 (.inl rfl)
theorem done715 : Solved row715 :=
  solve row715 _ live715 ready715 (.inl rfl)
theorem done716 : Solved row716 :=
  solve row716 _ live716 ready716 (.inr (by decide +kernel))
theorem done720 : Solved row720 :=
  solve row720 _ live720 ready720 (.inl rfl)
theorem done733 : Solved row733 :=
  solve row733 _ live733 ready733 (.inl rfl)
theorem done734 : Solved row734 :=
  solve row734 _ live734 ready734 (.inl rfl)
theorem done736 : Solved row736 :=
  solve row736 _ live736 ready736 (.inl rfl)
theorem done738 : Solved row738 :=
  solve row738 _ live738 ready738 (.inl rfl)
theorem done749 : Solved row749 :=
  solve row749 _ live749 ready749 (.inl rfl)
theorem done754 : Solved row754 :=
  solve row754 _ live754 ready754 (.inl rfl)
theorem done756 : Solved row756 :=
  solve row756 _ live756 ready756 (.inl rfl)
theorem done760 : Solved row760 :=
  solve row760 _ live760 ready760 (.inl rfl)
theorem done769 : Solved row769 :=
  solve row769 _ live769 ready769 (.inr (by decide +kernel))
theorem done771 : Solved row771 :=
  solve row771 _ live771 ready771 (.inl rfl)
theorem done772 : Solved row772 :=
  solve row772 _ live772 ready772 (.inl rfl)
theorem done784 : Solved row784 :=
  solve row784 _ live784 ready784 (.inr (by decide +kernel))
theorem done788 : Solved row788 :=
  solve row788 _ live788 ready788 (.inl rfl)
theorem done792 : Solved row792 :=
  solve row792 _ live792 ready792 (.inl rfl)
theorem done798 : Solved row798 :=
  solve row798 _ live798 ready798 (.inl rfl)
theorem done799 : Solved row799 :=
  solve row799 _ live799 ready799 (.inl rfl)
theorem done802 : Solved row802 :=
  solve row802 _ live802 ready802 (.inr (by decide +kernel))
theorem done809 : Solved row809 :=
  solve row809 _ live809 ready809 (.inl rfl)
theorem done815 : Solved row815 :=
  solve row815 _ live815 ready815 (.inl rfl)
theorem done817 : Solved row817 :=
  solve row817 _ live817 ready817 (.inl rfl)
theorem done819 : Solved row819 :=
  solve row819 _ live819 ready819 (.inl rfl)
theorem done820 : Solved row820 :=
  solve row820 _ live820 ready820 (.inl rfl)
theorem done822 : Solved row822 :=
  solve row822 _ live822 ready822 (.inl rfl)
theorem done823 : Solved row823 :=
  solve row823 _ live823 ready823 (.inl rfl)
end K2Fine
