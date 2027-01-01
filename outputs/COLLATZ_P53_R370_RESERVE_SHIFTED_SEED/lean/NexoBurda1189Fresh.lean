import NexoBurdaQ5
import NexoBurda1189Middle
namespace NexoBurda1189Fresh
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open Rest28Shadow34 (a ad)
open ShadowBurdaRational13 (Row entries)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def i : Nat := 3504286957149349
def e : Row := ⟨1189,⟨367781,1048576⟩,⟨6904,19683⟩,20⟩
theorem em : e∈entries := by simp [e,entries]
def t : Nat := 3341948468
def u : Nat := 815519745
def w : Nat := 15243946003
def l : Nat := 62732288
theorem origin : i=e.root.at t := by decide +kernel
theorem E : 13*e.base.at t=4+16^5*u := by decide +kernel
theorem R : 13*w=4+3^5*u := by decide +kernel
theorem W : w%2048=19 := by decide
theorem phase : i%2048=1189 := by decide
theorem ok : ShadowBurdaRational13StrictLow.good 5 e := by decide +kernel
theorem hit : NexoBurdaQ5.Guard i :=
  ⟨e,em,t,u,w,l,origin,ok,E,R,by decide +kernel,by decide⟩
theorem notOld : ¬ShadowBurdaRational13NetV2.Guard i := by
  rintro ⟨_,_,f,fm,s,p,v,x,eq,hp,EE,RR,TT⟩
  exact ShadowBurdaDirectLowV2.impossible e f em fm t s u v w 5 p (by omega)
    E R (by decide) EE (origin.symm.trans eq)
theorem notCheap : ¬ShadowBurdaRational13CheapNet.Guard i := by
  rintro ⟨_,_,f,fm,s,p,v,x,eq,hp,EE,RR⟩
  exact ShadowBurdaDirectLowV2.impossible e f em fm t s u v w 5 p (by omega)
    E R (by decide) EE (origin.symm.trans eq)
theorem notLow : ¬ShadowBurdaRational13LowNetV2.Guard i := by
  rintro ⟨_,_,f,fm,s,p,v,x,eq,hp,ok,EE,RR⟩
  exact ShadowBurdaDirectLowV2.impossible e f em fm t s u v w 5 p (by omega)
    E R (by decide) EE (origin.symm.trans eq)
theorem notDirectLow : ¬BurdaDirectLowDelta.Added i := by
  rintro ⟨_,_,f,fm,s,q,v,x,eq,hq,EE,RR,TT⟩
  by_cases lt : q<5
  · exact ShadowBurdaDirectLowV2.impossible f e fm em s t v u x q 5 lt
      EE RR (ShadowBurdaDirectLowV2.exactHeight q v x RR TT) E (eq.symm.trans origin)
  · have hq5 : q=5 := by omega
    subst q
    have ep := congrArg (fun n : Nat => n%2048) (origin.symm.trans eq)
    change e.root.at t%2048=f.root.at s%2048 at ep
    rw [ShadowBurdaRational13NetV2.phase e em t,ShadowBurdaRational13NetV2.phase f fm s] at ep
    have F := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ShadowBurdaRational13HistoricalCRTV2.uniqueRows e em) f fm)
    obtain ⟨A,D,B,C,pos⟩ := F.resolve_left (by omega)
    have er := origin.symm.trans eq
    simp only [Prog.at] at er
    rw [←A,←D] at er
    have ts : t=s := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel er)
    have ex : e.base.at t=f.base.at s := by simp [Prog.at,B,C,ts]
    rw [←ex] at EE
    have UV : u=v := Nat.eq_of_mul_eq_mul_left (by decide : 0<(16:Nat)^5) (Nat.add_left_cancel (E.symm.trans EE))
    rw [←UV] at RR
    have wx : w=x := Nat.eq_of_mul_eq_mul_left (by decide : 0<(13:Nat)) (R.trans RR.symm)
    rw [←wx,W] at TT
    omega
theorem net :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧ (ShadowBurdaRational13Strict.StrictGet i → Transfer i) := by
  have H := List.all_eq_true.mp ShadowBurdaRational13.checked e em
  simp only [ShadowBurdaRational13.entryOK,Bool.and_eq_true] at H
  have safe := ShadowBurdaGenericCheck.sound e.phase H.2
  have eq := ShadowBurdaRational13NetV2.rootForm e em t
  have h3 : e.root.at t%3≠2 := by decide
  have h54 : e.root.at t%54≠9 := by decide
  rw [eq] at h3 h54
  obtain ⟨l,c,x,y,z,v⟩ := ShadowBurdaGenericFreshV2.net _ _ safe h3 h54
  rw [←eq] at l c x y z v
  rw [←origin] at l c x y z v
  refine ⟨l,c,x,y,z,v,?_,?_,?_,NexoBurdaQ5.transfer i hit⟩
  · rw [origin]
    exact ShadowBurdaRational13NetV2.outsideThree e em t
  · intro G
    rw [origin] at G
    obtain ⟨_,_,f,fm,s,p,h,b,eq,_,_,_,_,_⟩ := G
    exact ShadowBurdaRational13NetV2.offAdj e em t f fm s eq
  · intro G
    rw [origin] at G
    obtain ⟨_,_,f,fm,s,h,b,eq,_,_,_,_,_⟩ := G
    exact ShadowBurdaRational13NetV2.offAdj e em t f fm s eq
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
    exact ShadowBurdaDirectLowV2.impossible e f em fm t s u v w 5 p (by omega)
      E R (by decide) EE (origin.symm.trans eq)
  · exact notCheap cheap.1
  · exact notLow low.1
  · obtain ⟨k, _, _, _, _, _, eq⟩ := high
    exact off _ eq

theorem offMiddle : ¬SignedUniversalDelta.Updated i := by
  intro h
  have H := NexoBurda1189Middle.beforeMiddle i phase h
  rcases H with (((((old|table)|reverse)|even)|odd)|direct)
  · exact offHigh.2 old
  · obtain ⟨k,_,eq⟩ := table
    exact NexoBurda1189Middle.off8 i phase _ eq
  · obtain ⟨k,_,eq⟩ := reverse
    exact NexoBurda1189Middle.off8 i phase _ eq
  · obtain ⟨k,_,_,_,eq⟩ := even
    exact NexoBurda1189Middle.off8 i phase _ eq
  · obtain ⟨k,eq⟩ := odd
    exact NexoBurda1189Middle.off8 i phase _ eq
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
end NexoBurda1189Fresh
#print axioms NexoBurda1189Fresh.after102
