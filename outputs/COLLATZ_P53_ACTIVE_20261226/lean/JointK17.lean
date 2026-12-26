import PartitionK17
namespace JointK17
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut Remaining0)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

def Extra (i : Nat) := LNewK17.Extra i ∨ LPortK17.Extra i
def Candidate (i : Nat) := Cut i ∨ Extra i
theorem disjoint {i : Nat} (a : LNewK17.Extra i) (b : LPortK17.Extra i) : False := by
  obtain ⟨_,e,u,rfl⟩ := a
  obtain ⟨_,f,v,rfl⟩ := b
  unfold LNewK17.org at e
  unfold LPortK17.org at f
  omega
theorem phase {i : Nat} (h : Extra i) : i%2048=167 := by
  rcases h with ⟨t,rfl,_⟩|⟨t,rfl,_⟩
  · unfold LNewK17.org; omega
  · unfold LPortK17.org; omega

def Get (a : Nat) := ∀ j, LiveNow j → ¬ Candidate j → NewDown a j → Transfer j
theorem pay {a d w : Nat} {p : Prog}
    (ok : Var167.checkLeaf (999999,999999) p)
    (price : AutoRank.check weights522 ⟨a,d,p.a,p.d⟩ = true)
    (off : p.at w%2048≠167 ∧ p.at w%2048≠1021)
    (get : Get (a+d*w)) : Transfer (p.at w) := by
  apply Var167.port ok
  rintro i live old rfl _
  apply get _ live
  · rintro (((c|j)|j|j)|e)
    · rcases LTwoK17.splitAll c with a|b
      · exact old a
      · exact off.1 (LTwoK17.phaseAll b)
    · exact off.2 (LTwoK17.phaseJ j)
    · obtain ⟨v,e⟩ := j
      apply off.2
      unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad at e
      omega
    · obtain ⟨v,_,e⟩ := j
      apply off.2
      unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad at e
      omega
    · exact off.1 (phase e)
  · exact AutoRank.sound weights522 ⟨a,d,p.a,p.d⟩ price w

theorem routeNew (w : Nat) (get : Get (org (20351+26244*w))) :
    Transfer (org (20351+26244*w)) := by
  rw [show org (20351+26244*w)=61647617964766231379617959+79496847203390844133441536*w by unfold org InputK17.org; omega] at get ⊢
  have pL : Transfer ((⟨65917175223983588167551,85002596691653613846528⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pN : Transfer ((⟨125139637339281343161835,161372117156811157536768⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pT : Transfer ((⟨7216182075436742219104869,9305529439445841837293568⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pR : Transfer ((⟨4566490219612313435527275,5888655348399321787662336⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pH : Transfer ((⟨3801116484180670798540797,4901678058638138910179328⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pB : Transfer ((⟨3905543296195665689780179,5036340233637956809654272⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pI : Transfer ((⟨10971951537186177411069661,14148730862126934905585664⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pJ : Transfer ((⟨171436742768534022047955,221073919720733357899776⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pP : Transfer ((⟨1735797020531406973235637,2238373437172425248735232⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have e0 := shift_meet (xp ⟨61647617964766231379617959,79496847203390844133441536⟩) 46 (xp ⟨65917175223983588167551,85002596691653613846528⟩) 71 (by decide +kernel) w
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨65917175223983588167551,85002596691653613846528⟩) 73 (xp ⟨125139637339281343161835,161372117156811157536768⟩) 66 (by decide +kernel) w
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨125139637339281343161835,161372117156811157536768⟩) 64 (xp ⟨7216182075436742219104869,9305529439445841837293568⟩) 54 (by decide +kernel) w
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨7216182075436742219104869,9305529439445841837293568⟩) 54 (xp ⟨4566490219612313435527275,5888655348399321787662336⟩) 47 (by decide +kernel) w
  rw [yp_at,xp_at] at e3
  have e4 := shift_meet (yp ⟨4566490219612313435527275,5888655348399321787662336⟩) 47 (xp ⟨3801116484180670798540797,4901678058638138910179328⟩) 61 (by decide +kernel) w
  rw [yp_at,xp_at] at e4
  have e5 := shift_meet (yp ⟨3801116484180670798540797,4901678058638138910179328⟩) 61 (xp ⟨3905543296195665689780179,5036340233637956809654272⟩) 23 (by decide +kernel) w
  rw [yp_at,xp_at] at e5
  have e6 := shift_meet (yp ⟨3905543296195665689780179,5036340233637956809654272⟩) 23 (xp ⟨10971951537186177411069661,14148730862126934905585664⟩) 34 (by decide +kernel) w
  rw [yp_at,xp_at] at e6
  have e7 := shift_meet (yp ⟨10971951537186177411069661,14148730862126934905585664⟩) 34 (xp ⟨171436742768534022047955,221073919720733357899776⟩) 28 (by decide +kernel) w
  rw [yp_at,xp_at] at e7
  have e8 := shift_meet (yp ⟨171436742768534022047955,221073919720733357899776⟩) 28 (xp ⟨1735797020531406973235637,2238373437172425248735232⟩) 25 (by decide +kernel) w
  rw [yp_at,xp_at] at e8
  have e9 := shift_meet (yp ⟨1735797020531406973235637,2238373437172425248735232⟩) 25 (yp ⟨61647617964766231379617959,79496847203390844133441536⟩) 46 (by decide +kernel) w
  rw [yp_at,yp_at] at e9
  exact fun hx => (e9 (pP (e8 (pJ (e7 (pI (e6 (pB (e5 (pH (e4 (pR (e3 (pT (e2 (pN (e1 (pL (e0 hx)))))))))))))))))))

theorem routePort (w : Nat) (get : Get (org (13790+26244*w))) :
    Transfer (org (13790+26244*w)) := by
  rw [show org (13790+26244*w)=41773406163918520346257575+79496847203390844133441536*w by unfold org InputK17.org; omega] at get ⊢
  have pL : Transfer ((⟨44666526051070184705919,85002596691653613846528⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pN : Transfer ((⟨84796608050078553777643,161372117156811157536768⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pT : Transfer ((⟨4889799715575281759781477,9305529439445841837293568⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pR : Transfer ((⟨3094326382512482988611691,5888655348399321787662336⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pH : Transfer ((⟨2575696969521136070995965,4901678058638138910179328⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pB : Transfer ((⟨2646458237786176487366611,5036340233637956809654272⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pI : Transfer ((⟨7434768821654443684673245,14148730862126934905585664⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pJ : Transfer ((⟨116168262838350682573011,221073919720733357899776⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pP : Transfer ((⟨1176203661238300661051829,2238373437172425248735232⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have e0 := shift_meet (xp ⟨41773406163918520346257575,79496847203390844133441536⟩) 46 (xp ⟨44666526051070184705919,85002596691653613846528⟩) 71 (by decide +kernel) w
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨44666526051070184705919,85002596691653613846528⟩) 71 (xp ⟨84796608050078553777643,161372117156811157536768⟩) 64 (by decide +kernel) w
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨84796608050078553777643,161372117156811157536768⟩) 64 (xp ⟨4889799715575281759781477,9305529439445841837293568⟩) 54 (by decide +kernel) w
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨4889799715575281759781477,9305529439445841837293568⟩) 54 (xp ⟨3094326382512482988611691,5888655348399321787662336⟩) 47 (by decide +kernel) w
  rw [yp_at,xp_at] at e3
  have e4 := shift_meet (yp ⟨3094326382512482988611691,5888655348399321787662336⟩) 47 (xp ⟨2575696969521136070995965,4901678058638138910179328⟩) 61 (by decide +kernel) w
  rw [yp_at,xp_at] at e4
  have e5 := shift_meet (yp ⟨2575696969521136070995965,4901678058638138910179328⟩) 61 (xp ⟨2646458237786176487366611,5036340233637956809654272⟩) 23 (by decide +kernel) w
  rw [yp_at,xp_at] at e5
  have e6 := shift_meet (yp ⟨2646458237786176487366611,5036340233637956809654272⟩) 23 (xp ⟨7434768821654443684673245,14148730862126934905585664⟩) 34 (by decide +kernel) w
  rw [yp_at,xp_at] at e6
  have e7 := shift_meet (yp ⟨7434768821654443684673245,14148730862126934905585664⟩) 34 (xp ⟨116168262838350682573011,221073919720733357899776⟩) 28 (by decide +kernel) w
  rw [yp_at,xp_at] at e7
  have e8 := shift_meet (yp ⟨116168262838350682573011,221073919720733357899776⟩) 28 (xp ⟨1176203661238300661051829,2238373437172425248735232⟩) 25 (by decide +kernel) w
  rw [yp_at,xp_at] at e8
  have e9 := shift_meet (yp ⟨1176203661238300661051829,2238373437172425248735232⟩) 25 (yp ⟨41773406163918520346257575,79496847203390844133441536⟩) 46 (by decide +kernel) w
  rw [yp_at,yp_at] at e9
  exact fun hx => (e9 (pP (e8 (pJ (e7 (pI (e6 (pB (e5 (pH (e4 (pR (e3 (pT (e2 (pN (e1 (pL (e0 hx)))))))))))))))))))
theorem active_iff : Remaining0 ↔ Rest Candidate := by
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (.inl h))
  · intro rem i live out
    by_cases h : Extra i
    · rcases h with ⟨t,rfl,u,rfl⟩|⟨t,rfl,u,rfl⟩
      · exact routeNew u (fun j lj oj _ => rem j lj oj)
      · exact routePort u (fun j lj oj _ => rem j lj oj)
    · exact rem i live (fun e => e.elim out h)
theorem onFamily (q : Nat) : Candidate (org (qt q)) := by
  by_cases h : Cut (org (qt q))
  · exact .inl h
  rcases partition q h with a|a|a|a
  · exact .inr (.inr ⟨qt q,rfl,q/4,by unfold qt; omega⟩)
  · exact .inr (.inl ⟨qt q,rfl,q/4,by unfold qt; omega⟩)
  · exact .inr (.inr ⟨qt q,rfl,q/4,by unfold qt; omega⟩)
  · exact .inr (.inl ⟨qt q,rfl,q/4,by unfold qt; omega⟩)
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Cut i ∧ Candidate i) ↔
      ∃ q, i=org (qt q) ∧ q%8≠0 ∧ ¬InputK17.Guard (qt q) := by
  constructor
  · rintro ⟨_,out,old|h⟩
    · exact (out old).elim
    have e : ∃ q, i=org (qt q) := by
      rcases h with ⟨_,e,w,rfl⟩|⟨_,e,w,rfl⟩
      · exact ⟨3+4*w,by rw [e]; unfold LNewK17.org org InputK17.org qt; omega⟩
      · exact ⟨2+4*w,by rw [e]; unfold LPortK17.org org InputK17.org qt; omega⟩
    obtain ⟨q,rfl⟩ := e
    exact ⟨q,rfl,fun a => out ((onQ q).mpr (.inl a)),fun a => out (ofInput a)⟩
  · rintro ⟨q,rfl,nz,no⟩
    exact ⟨LPortK17.fresh _,qtOld q no nz,onFamily q⟩
theorem next_iff (n : Nat) :
    (LiveNow (org (vt n)) ∧ ¬Candidate (org (vt n))) ↔ ¬InputK17.Guard (vt n) := by
  constructor
  · exact fun h g => h.2 (.inl (ofInput g))
  · intro no
    refine ⟨LPortK17.fresh _,?_⟩
    rintro (old|⟨_,e,s,rfl⟩|⟨_,e,s,rfl⟩)
    · exact vtOld n no old
    · unfold org InputK17.org vt LNewK17.org at e
      omega
    · unfold org InputK17.org vt LPortK17.org at e
      omega
theorem next_live (s : Nat) :
    LiveNow (org (vt (8*s))) ∧ ¬Candidate (org (vt (8*s))) := by
  apply (next_iff _).mpr
  rintro ⟨h,m,e,hg⟩
  dsimp [InputK17.mid,Prog.at,vt] at e
  cases h with
  | zero => simp only [Nat.pow_zero,Nat.one_mul] at e hg; omega
  | succ h =>
    rw [Nat.pow_succ,Nat.mul_right_comm (2^h) 2 m] at e
    cases h with
    | zero => simp only [Nat.pow_zero,Nat.one_mul,Nat.pow_one] at e hg; omega
    | succ k => rw [Nat.pow_succ,Nat.mul_right_comm (2^k) 2 m] at e; omega
theorem only_next (v : Nat) :
    ¬Candidate (org (20+81*v)) ↔ v%27=16 ∧ ¬InputK17.Guard (20+81*v) := by
  constructor
  · intro out
    have no : ¬InputK17.Guard (20+81*v) := fun g => out (.inl (ofInput g))
    refine ⟨?_,no⟩
    by_cases h : v%27=16
    · exact h
    exfalso
    apply out
    by_cases d : v%3=2
    · obtain ⟨w,rfl⟩ : ∃ w, v=2+3*w := ⟨v/3,by omega⟩
      by_cases a : w%27=2
      · rw [show 20+81*(2+3*w)=qt (w/27) by unfold qt; omega]
        exact onFamily _
      left
      by_cases b : w%3=1
      · have c : LTwoK17.Candidate (org (20+81*(2+3*w))) :=
          .inr ⟨20+81*(2+3*w),rfl,w/3,by omega⟩
        exact .inl (.inl c)
      by_cases f : w%24=2
      · have c : FreeK17.Candidate (org (20+81*(2+3*w))) :=
          .inr ⟨20+81*(2+3*w),rfl,w/24,by omega⟩
        repeat first | exact c | left
      by_cases g : w%24=18
      · have c : PortK17.Candidate (org (20+81*(2+3*w))) :=
          .inr ⟨20+81*(2+3*w),rfl,w/24,by omega⟩
        repeat first | exact c | left
      have c : PrefixK17.Candidate (org (20+81*(2+3*w))) :=
        .inr ⟨20+81*(2+3*w),rfl,no,w,by omega,(PrefixK17.domain_iff _).mpr ⟨b,a⟩,f,g⟩
      repeat first | exact c | left
    · have c : SwitchK17.Candidate (org (20+81*v)) :=
        .inr ⟨20+81*v,rfl,no,v,rfl,(SwitchK17.domain_iff _).mpr ⟨d,h⟩⟩
      repeat first | exact c | left
  · rintro ⟨h,no⟩
    have e : 20+81*v=vt (v/27) := by unfold vt; omega
    rw [e] at no ⊢
    exact ((next_iff _).mpr no).2
end JointK17
