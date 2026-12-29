import NexoBurdaQ5
import NexoBurda997Middle
import K2R370Phase997BaseFresh
namespace NexoBurda997Fresh
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open Rest28Shadow34 (a ad)
open ShadowBurdaRational13 (Row entries)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def i : Nat := 24026085
theorem phase : i%2048=997 := by decide
def e0 : Row := ⟨997,⟨3045,4096⟩,⟨181,243⟩,12⟩
theorem e0mem : e0∈entries := by simp [e0,entries]
theorem baseEq (e : Row) (em : e∈entries) (t : Nat) (eq : i=e.root.at t) : e.base.at t=1425376 := by
  have ep := congrArg (fun x : Nat => x%2048) eq
  change i%2048=(e.root.at t)%2048 at ep
  rw [phase,ShadowBurdaRational13NetV2.phase e em t] at ep
  have H := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ShadowBurdaRational13HistoricalCRTV2.uniqueRows e em) e0 e0mem)
  obtain ⟨A,D,B,C,pos⟩ := H.resolve_left (by dsimp [e0]; omega)
  dsimp [e0] at A D B C
  simp only [Prog.at] at eq ⊢
  rw [A,D] at eq
  rw [B,C]
  dsimp [i] at eq
  omega
theorem ratPos (e : Row) (em : e∈entries) (t q u : Nat) (eq : i=e.root.at t) (hq : 0<q)
    (E : 13*e.base.at t=4+16^q*u) : False := by
  rw [baseEq e em t eq] at E
  cases q with
  | zero => omega
  | succ q =>
    rw [Nat.pow_succ,Nat.mul_comm (16^q) 16,Nat.mul_assoc] at E
    omega
theorem notOld : ¬ShadowBurdaRational13NetV2.Guard i := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,hq,E,_,_⟩
  exact ratPos e em t q u eq (by omega) E
theorem notCheap : ¬ShadowBurdaRational13CheapNet.Guard i := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,hq,E,_⟩
  exact ratPos e em t q u eq (by omega) E
theorem notLow : ¬ShadowBurdaRational13LowNetV2.Guard i := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,hq,_,E,_⟩
  exact ratPos e em t q u eq (by omega) E
theorem notDirectLow : ¬BurdaDirectLowDelta.Added i := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,hq,E,R,hW⟩
  by_cases z : q=0
  · subst q
    rw [baseEq e em t eq] at E
    simp at E R
    have ew : w=1425376 := by omega
    rw [ew] at hW
    exact (by decide : ¬(1425376%2048=1176 ∨ 1425376%2048=1319)) hW
  · exact ratPos e em t q u eq (by omega) E
theorem noThree : ¬ShadowBurdaThreeBank.Guard i := by
  rintro ⟨_,_,b,bm,f,fm,r,rm,w,eq⟩
  have B : ShadowBurdaThreeBank.banks.all (fun b =>
    (ShadowBurdaThreeBank.safeEntries b).all (fun f => decide (f.root.d=2048 ∧ f.root.a≠997)))=true := by decide +kernel
  have H := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp B b bm) f fm)
  have hf := (ShadowBurdaGenericCheck.sound f.root.a (List.mem_filter.mp fm).2).1.1
  have ep := congrArg (fun q : Nat => q%2048) eq
  change i%2048=(ShadowBurdaGenericCheck.cylinder f r w)%2048 at ep
  rw [phase] at ep
  unfold ShadowBurdaGenericCheck.cylinder Prog.at at ep
  rw [H.1] at ep
  exact H.2 (by omega)
theorem noAdj (f : ShadowBurdaGenericGroup.Entry) (fm : f∈ShadowBurdaAdjacentAdaptiveV3.entries)
    (u : Nat) (eq : i=f.root.at u) : False := by
  have B : ShadowBurdaAdjacentAdaptiveV3.entries.all (fun f => decide (f.root.d=2048 ∧ f.root.a<2048 ∧ f.root.a≠997))=true := by decide +kernel
  have H := of_decide_eq_true (List.all_eq_true.mp B f fm)
  have ep := congrArg (fun q : Nat => q%2048) eq
  change i%2048=(f.root.at u)%2048 at ep
  rw [phase] at ep
  unfold Prog.at at ep
  rw [H.1] at ep
  exact H.2.2 (by omega)
theorem net :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧ True := by
  have early := K2R370Phase997BaseFresh.fresh
  refine ⟨early.1,early.2,by decide,by decide,by decide,by decide,noThree,?_,?_,True.intro⟩
  · rintro ⟨_,_,f,fm,s,p,h,b,eq,_,_,_,_,_⟩
    exact noAdj f fm s eq
  · rintro ⟨_,_,f,fm,s,h,b,eq,_,_,_,_,_⟩
    exact noAdj f fm s eq
theorem offHigh :
    LiveNow i ∧ ¬Nine1175HighDelta.Updated i := by
  obtain ⟨live, old, p1037, p1663, p471, p1175, offBank, offOdd, offEven, _⟩ := net
  have off (u : Nat) (eq : i = Forward1175ThreeDelta.a u) : False :=
    p1175 (by rw [eq]; exact Forward1175ThreeDelta.phase u)
  refine ⟨live, ?_⟩
  rintro ((((((((((((((((((((((((h | original1037) | original471) | dyadic) | complement) | wide471) |
      three) | neighbor) | t24) | v146) | point) | v80) | selector) | bank) | adaptive) | minus) | adjacent) | inverseNine) | even) | h8) | rational) | historical) | cheap) | low) | high)
  · exact old h
  · obtain ⟨t, eq⟩ := original1037
    exact p1037 (by rw [eq]; omega)
  · obtain ⟨t, eq⟩ := original471
    exact p471 (by rw [eq]; unfold Forward471Delta.a; omega)
  · rcases dyadic with ⟨v, _, _, eq⟩ | ⟨v, _, eq⟩
    · exact p1037 (by rw [eq]; omega)
    · exact p1663 (by rw [eq]; omega)
  · rcases complement with ⟨v, _, _, eq⟩ | ⟨v, _, _, eq⟩
    · exact p1037 (by rw [eq]; omega)
    · exact p1663 (by rw [eq]; omega)
  · obtain ⟨v, _, _, _, eq⟩ := wide471
    exact p471 (by rw [eq]; unfold ForwardDyadic471Delta.a; omega)
  · obtain ⟨u, _, eq⟩ := three
    exact off u eq
  · obtain ⟨u, _, eq⟩ := neighbor
    exact off u eq
  · obtain ⟨t, _, eq⟩ := t24
    exact off _ eq
  · obtain ⟨v, _, eq⟩ := v146
    exact off _ eq
  · exact off 19 point
  · obtain ⟨v, _, eq⟩ := v80
    exact off _ eq
  · obtain ⟨w, _, _, eq⟩ := selector
    exact off _ eq
  · exact offBank bank
  · obtain ⟨w, _, eq⟩ := adaptive
    exact off _ eq
  · obtain ⟨w, _, _, eq⟩ := minus
    exact off _ eq
  · exact offOdd adjacent
  · obtain ⟨k, _, _, eq⟩ := inverseNine
    exact off _ eq
  · exact offEven even
  · obtain ⟨t, eq⟩ := h8
    exact off _ eq

  · exact notOld rational
  · obtain ⟨_,_,f,fm,s,p,v,x,eq,hp,EE,RR⟩ := historical.1
    exact ratPos f fm s p v eq (by omega) EE
  · exact notCheap cheap.1
  · exact notLow low.1
  · obtain ⟨k, _, _, _, _, _, eq⟩ := high
    exact off _ eq

theorem offMiddle : ¬SignedUniversalDelta.Updated i := by
  intro h
  have H := NexoBurda997Middle.beforeMiddle i phase h
  rcases H with (((((old|table)|reverse)|even)|odd)|direct)
  · exact offHigh.2 old
  · obtain ⟨k,_,eq⟩ := table
    exact NexoBurda997Middle.off8 i phase _ eq
  · obtain ⟨k,_,eq⟩ := reverse
    exact NexoBurda997Middle.off8 i phase _ eq
  · obtain ⟨k,_,_,_,eq⟩ := even
    exact NexoBurda997Middle.off8 i phase _ eq
  · obtain ⟨k,eq⟩ := odd
    exact NexoBurda997Middle.off8 i phase _ eq
  · exact notDirectLow direct
theorem early : LiveNow i := offHigh.1
theorem same (t : Nat) (E : i=Q19Second.org t) : False := by
  dsimp only [i,Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,a,ad] at E
  omega
theorem off167 (u : Nat) (E : i=K16Q64.A.at u) : False := by
  have P := phase
  rw [E] at P
  simp only [K16Q64.A,Prog.at] at P
  omega
theorem offIndependent : ¬Independent469Delta.Updated i := by
  intro h
  exact offMiddle ((MinYRecCommonLateFresh.beforeLate i (by decide)).mp h)
theorem witness : LiveNow i ∧ ¬Job37CrossCycleChain229Delta.Updated i := by
  refine ⟨early,?_⟩
  intro h
  rcases h with (((((((((((((((old|h20)|h21)|h22)|h24)|h25)|h26)|h27)|h28)|h29)|h30)|h31)|h32)|h33)|h36)|h37)
  · exact offIndependent old
  · obtain ⟨⟨u,E⟩,_,_⟩:=h20
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h21
    exact same _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h22
    exact off167 _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h24
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h25
    exact same _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h26
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h27
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h28
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h29
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h30
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h31
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h32
    exact off167 _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h33
    exact off167 _ E
  · obtain ⟨⟨g,u,E⟩,_,_⟩:=h36
    exact off167 _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h37
    exact off167 _ E
theorem after38 : LiveNow i ∧ ¬Job38Positive2Delta.Updated i := by
  refine ⟨witness.1,?_⟩
  rintro (old|hit)
  · exact witness.2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · exact off167 _ E
    · exact same _ E
theorem after39 : LiveNow i ∧ ¬Job39HighShadowDelta.Updated i := by
  refine ⟨after38.1,?_⟩
  rintro (old|hit)
  · exact after38.2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · exact off167 _ E
    · exact same _ E
theorem after40 : LiveNow i ∧ ¬Job40HighShadow13Delta.Updated i := by
  refine ⟨after39.1,?_⟩
  rintro (old|hit)
  · exact after39.2 old
  · obtain ⟨v,_,E⟩ := hit.1
    exact off167 _ E
theorem after51 : LiveNow i ∧ ¬Job51AllDelta.Updated i := by
  refine ⟨after40.1,?_⟩
  intro h
  rcases h with (((((((((((old|h41)|h42)|h43)|h44)|h45)|h46)|h47)|h48)|h49)|h50)|h51)
  · exact after40.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩ := h41
    exact same _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h42
    exact off167 _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h43
    exact off167 _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h44
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h45
    exact off167 _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h46
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h47
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h48
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h49
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h50
    exact off167 _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h51
    exact off167 _ E
theorem after53 : LiveNow i ∧ ¬Job53T45Delta1021.Updated i := by
  refine ⟨after51.1,?_⟩
  rintro (old|hit)
  · exact after51.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after54 : LiveNow i ∧ ¬Job54Offset17Delta1021.Updated i := by
  refine ⟨after53.1,?_⟩
  rintro (old|hit)
  · exact after53.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after55 : LiveNow i ∧ ¬Job55Gap54Delta1021.Updated i := by
  refine ⟨after54.1,?_⟩
  rintro (old|hit)
  · exact after54.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after56 : LiveNow i ∧ ¬Job56Gap47Delta1021.Updated i := by
  refine ⟨after55.1,?_⟩
  rintro (old|hit)
  · exact after55.2 old
  · obtain ⟨⟨e,he,c,hc,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after57 : LiveNow i ∧ ¬Job57Gap14Delta1021.Updated i := by
  refine ⟨after56.1,?_⟩
  rintro (old|hit)
  · exact after56.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after58 : LiveNow i ∧ ¬Job58Gap8Delta1021.Updated i := by
  refine ⟨after57.1,?_⟩
  rintro (old|hit)
  · exact after57.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after59 : LiveNow i ∧ ¬Job59Run2Delta1021.Updated i := by
  refine ⟨after58.1,?_⟩
  rintro (old|hit)
  · exact after58.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after60 : LiveNow i ∧ ¬Job60ExtraEvenDelta1021.Updated i := by
  refine ⟨after59.1,?_⟩
  rintro (old|hit)
  · exact after59.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after61 : LiveNow i ∧ ¬Job61RedV41Delta1021.Updated i := by
  refine ⟨after60.1,?_⟩
  rintro (old|hit)
  · exact after60.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after62 : LiveNow i ∧ ¬Job62ThreeEvenDelta1021.Updated i := by
  refine ⟨after61.1,?_⟩
  rintro (old|hit)
  · exact after61.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after63 : LiveNow i ∧ ¬Job63ThreeEvenOddDelta1021.Updated i := by
  refine ⟨after62.1,?_⟩
  rintro (old|hit)
  · exact after62.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after64 : LiveNow i ∧ ¬Job64RedV43Delta1021.Updated i := by
  refine ⟨after63.1,?_⟩
  rintro (old|hit)
  · exact after63.2 old
  · obtain ⟨⟨row,mem,w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after65 : LiveNow i ∧ ¬Job65H9RationalDelta.Updated i := by
  refine ⟨after64.1,?_⟩
  rintro (old|hit)
  · exact after64.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after66 : LiveNow i ∧ ¬Job66RedV44Delta1021.Updated i := by
  refine ⟨after65.1,?_⟩
  rintro (old|hit)
  · exact after65.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after67 : LiveNow i ∧ ¬Job67RationalHeightDelta.Updated i := by
  refine ⟨after66.1,?_⟩
  rintro (old|hit)
  · exact after66.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after68 : LiveNow i ∧ ¬Job68RedV45Delta1021.Updated i := by
  refine ⟨after67.1,?_⟩
  rintro (old|hit)
  · exact after67.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after69 : LiveNow i ∧ ¬Job69RedRecutDelta1021.Updated i := by
  refine ⟨after68.1,?_⟩
  rintro (old|hit)
  · exact after68.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after70 : LiveNow i ∧ ¬Job70RedV47Delta1021.Updated i := by
  refine ⟨after69.1,?_⟩
  rintro (old|hit)
  · exact after69.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after71 : LiveNow i ∧ ¬Job71RedV47JointDelta1021.Updated i := by
  refine ⟨after70.1,?_⟩
  rintro (old|hit)
  · exact after70.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after72 : LiveNow i ∧ ¬Job72RedV48Delta1021.Updated i := by
  refine ⟨after71.1,?_⟩
  rintro (old|hit)
  · exact after71.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after73 : LiveNow i ∧ ¬Job73RedV49Delta1021.Updated i := by
  refine ⟨after72.1,?_⟩
  rintro (old|hit)
  · exact after72.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after74 : LiveNow i ∧ ¬Job74RedV50Delta1021.Updated i := by
  refine ⟨after73.1,?_⟩
  rintro (old|hit)
  · exact after73.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after75 : LiveNow i ∧ ¬Job75RedV51Delta1021.Updated i := by
  refine ⟨after74.1,?_⟩
  rintro (old|hit)
  · exact after74.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after76 : LiveNow i ∧ ¬Job76RedV52Delta1021.Updated i := by
  refine ⟨after75.1,?_⟩
  rintro (old|hit)
  · exact after75.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after77 : LiveNow i ∧ ¬Job77V73DirectDelta1021.Updated i := by
  refine ⟨after76.1,?_⟩
  rintro (old|hit)
  · exact after76.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after78 : LiveNow i ∧ ¬Job78V75DirectDelta1021.Updated i := by
  refine ⟨after77.1,?_⟩
  rintro (old|hit)
  · exact after77.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after79 : LiveNow i ∧ ¬Job79V76WideDelta1021.Updated i := by
  refine ⟨after78.1,?_⟩
  rintro (old|hit)
  · exact after78.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after80 : LiveNow i ∧ ¬Job80V77UnionDelta1021.Updated i := by
  refine ⟨after79.1,?_⟩
  rintro (old|hit)
  · exact after79.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after81 : LiveNow i ∧ ¬Job81V78GapTwoDelta1021.Updated i := by
  refine ⟨after80.1,?_⟩
  rintro (old|hit)
  · exact after80.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after82 : LiveNow i ∧ ¬Job82V79HeightDelta1021.Updated i := by
  refine ⟨after81.1,?_⟩
  rintro (old|hit)
  · exact after81.2 old
  · obtain ⟨⟨w,⟨h,u,hp,hu,G,_⟩,E⟩,_,_⟩:=hit
    exact same _ E
theorem after83 : LiveNow i ∧ ¬Job83V80MinusDelta1021.Updated i := by
  refine ⟨after82.1,?_⟩
  rintro (old|hit)
  · exact after82.2 old
  · obtain ⟨⟨w,⟨G,_⟩,E⟩,_,_⟩:=hit
    exact same _ E
theorem after84 : LiveNow i ∧ ¬Job84V81ReverseDelta1021.Updated i := by
  refine ⟨after83.1,?_⟩
  rintro (old|hit)
  · exact after83.2 old
  · obtain ⟨⟨w,⟨G,_,_⟩,E⟩,_,_⟩:=hit
    exact same _ E
theorem after85 : LiveNow i ∧ ¬Job85V82SevenDelta1021.Updated i := by
  refine ⟨after84.1,?_⟩
  rintro (old|hit)
  · exact after84.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after86 : LiveNow i ∧ ¬Job86V83FiveDelta1021.Updated i := by
  refine ⟨after85.1,?_⟩
  rintro (old|hit)
  · exact after85.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after87 : LiveNow i ∧ ¬Job87EarlyAnchor75Delta1021.Updated i := by
  refine ⟨after86.1,?_⟩
  rintro (old|hit)
  · exact after86.2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change i=NexoJob86EarlyAnchor75.O.at v at E
    rw [NexoJob86EarlyAnchor75.origin] at E
    exact same _ E
#print axioms after87

theorem after88 : LiveNow i ∧ ¬Job88Early75MaxDelta1021.Updated i := by
  refine ⟨after87.1,?_⟩
  rintro (old|hit)
  · exact after87.2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change i=NexoJob87Early75Max.O.at v at E
    rw [NexoJob87Early75Max.origin] at E
    dsimp only [i,a,ad] at E
    omega
#print axioms after88

theorem after89 : LiveNow i ∧ ¬Job89AnchorX50Inv3MaxDelta1021.Updated i := by
  refine ⟨after88.1,?_⟩
  rintro (old|hit)
  · exact after88.2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change i=NexoAnchorX50Inv3Max.O.at v at E
    dsimp only [i,NexoAnchorX50Inv3Max.O,Prog.at] at E
    omega
#print axioms after89
theorem after90 : LiveNow i ∧ ¬Job90OddRest28Anchor33Delta1021.Updated i := by
  refine ⟨after89.1,?_⟩
  rintro (old|hit)
  · exact after89.2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change i=NexoOddRest28Anchor33.O.at v at E
    dsimp only [i,NexoOddRest28Anchor33.O,Prog.at] at E
    omega
#print axioms after90
theorem after91 : LiveNow i ∧ ¬Job91OddRest28W23Delta1021.Updated i := by
  refine ⟨after90.1,?_⟩
  rintro (old|hit)
  · exact after90.2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · change i=NexoOddRest28AnchorW2.O.at v at E
      dsimp only [i,NexoOddRest28AnchorW2.O,Prog.at] at E
      omega
    · change i=NexoOddRest28AnchorW3.O.at v at E
      dsimp only [i,NexoOddRest28AnchorW3.O,Prog.at] at E
      omega
#print axioms after91
theorem after92 : LiveNow i ∧ ¬Job92Shared14BankDelta1021.Updated i := by
  refine ⟨after91.1,?_⟩
  rintro (old|hit)
  · exact after91.2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change i=(NexoShared14Bank.lift NexoShared14Bank.O g).at v at E
    rw [NexoShared14Bank.lift_at] at E
    dsimp only [i,NexoShared14Bank.O,Prog.at] at E
    omega
#print axioms after92
theorem after93 : LiveNow i ∧ ¬Job93Shared29BankDelta1021.Updated i := by
  refine ⟨after92.1,?_⟩
  rintro (old|hit)
  · exact after92.2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change i=(NexoShared29Bank.lift NexoShared29Bank.O g).at v at E
    rw [NexoShared29Bank.lift_at] at E
    dsimp only [i,NexoShared29Bank.O,Prog.at] at E
    omega
#print axioms after93
theorem after94 : LiveNow i ∧ ¬Job94PaletteChainDelta1021.Updated i := by
  refine ⟨after93.1,?_⟩
  rintro (old|hit)
  · exact after93.2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change i=(NexoPaletteChainBank.lift NexoPaletteChainBank.O g).at v at E
    rw [NexoPaletteChainBank.lift_at] at E
    dsimp only [i,NexoPaletteChainBank.O,NexoShared29Bank.O,Prog.at] at E
    omega
#print axioms after94
theorem after95 : LiveNow i ∧ ¬Job95PaletteHistory63Delta1021.Updated i := by
  refine ⟨after94.1,?_⟩
  rintro (old|hit)
  · exact after94.2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change i=(NexoPaletteHistoricalBridge63Variable.O g).at v at E
    dsimp only [i,NexoPaletteHistoricalBridge63Variable.O,Prog.at] at E
    simp only [Nat.mul_assoc] at E
    omega
#print axioms after95
theorem after96 : LiveNow i ∧ ¬Job96PaletteGuardedIx2Delta1021.Updated i := by
  refine ⟨after95.1,?_⟩
  rintro (old|hit)
  · exact after95.2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · change i=(NexoPaletteGuardedIx2Bank.O 110).at v at E
      dsimp only [i,NexoPaletteGuardedIx2Bank.O,Prog.at] at E
      omega
    · change i=(NexoPaletteGuardedIx2Bank.O 113).at v at E
      dsimp only [i,NexoPaletteGuardedIx2Bank.O,Prog.at] at E
      omega
#print axioms after96
theorem after97 : LiveNow i ∧ ¬Job97UniformIx2TripleDelta1021.Updated i := by
  refine ⟨after96.1,?_⟩
  rintro (old|hit)
  · exact after96.2 old
  · rcases hit.1 with ⟨g,hg,v,E⟩|⟨g,hg,v,E⟩
    · change i=(NexoUniformIx2Bridge.O g).at v at E
      dsimp only [i,NexoUniformIx2Bridge.O,NexoUniformIx2Bridge.lift,Prog.at] at E
      simp only [Nat.mul_assoc] at E
      omega
    · change i=(NexoPaletteTripleCommonBank.O g).at v at E
      dsimp only [i,NexoPaletteTripleCommonBank.O,NexoPaletteTripleCommonBank.lift,Prog.at] at E
      simp only [Nat.mul_assoc] at E
      omega
#print axioms after97
theorem after98 : LiveNow i ∧ ¬Job98WholeOddRest28Delta1021.Updated i := by
  refine ⟨after97.1,?_⟩
  rintro (old|hit)
  · exact after97.2 old
  · obtain ⟨w,E⟩:=hit.1
    change i=NexoShared29Bank.O.at w at E
    dsimp [i,NexoShared29Bank.O,Prog.at] at E
    omega
theorem after99 : LiveNow i ∧ ¬Job99WholeEvenRest28Delta1021.Updated i := by
  refine ⟨after98.1,?_⟩
  rintro (old|hit)
  · exact after98.2 old
  · obtain ⟨w,E⟩:=hit.1
    change i=NexoEvenRest28Uniform.O.at w at E
    dsimp [i,NexoEvenRest28Uniform.O,Prog.at] at E
    omega
#print axioms after99
theorem after100 : LiveNow i ∧ ¬Job100Phase1021Gap6Delta.Updated i := by
  refine ⟨after99.1,?_⟩
  rintro (old|hit)
  · exact after99.2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change i=(NexoPhase1021Gap6Direct.O g).at v at E
    dsimp only [i,NexoPhase1021Gap6Direct.O,Prog.at] at E
    simp only [Nat.mul_assoc] at E
    omega
#print axioms after100
theorem after101 : LiveNow i ∧ ¬Job101Phase1021Shadow39Delta.Updated i := by
  refine ⟨after100.1,?_⟩
  rintro (old|hit)
  · exact after100.2 old
  · obtain ⟨v,E⟩ := hit.1
    change i=NexoPhase1021Shadow39.Whole v at E
    dsimp [i,NexoPhase1021Shadow39.Whole] at E
    omega
#print axioms after101
theorem after102 : LiveNow i ∧ ¬Job102Phase1021SignedGap6Delta.Updated i := by
  refine ⟨after101.1,?_⟩
  rintro (old|hit)
  · exact after101.2 old
  · obtain ⟨v,E⟩ := hit.1
    change i=NexoPhase1021SignedGap6Direct.O.at v at E
    dsimp [i,NexoPhase1021SignedGap6Direct.O,Prog.at] at E
    omega
#print axioms after102
end NexoBurda997Fresh
#print axioms NexoBurda997Fresh.after102
