import LTwoK17
import CollatzResidualBase0Rank0P53J22K17
namespace LNewK17
open Mask167 RankedUnion
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Balance (Live NewDown weights522)
open Phase85Unweighted
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

def org (t : Nat) := 1514572135265484187815+3029143697736276639744*t
def mid : Prog := ⟨54709504911025734905,109418989131512359209⟩
def hi : Prog := ⟨164128514733077204717,328256967394537077627⟩
def Guard (t : Nat) := ∃ s, t=20351+26244*s
def Extra (i : Nat) := ∃ t, i=org t ∧ Guard t
def Candidate (i : Nat) := LTwoK17.Candidate i ∨ Extra i
def Union (i : Nat) := LTwoK17.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,rfl,_⟩
  · exact LTwoK17.residue old
  · unfold org
    omega

def Get (a : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
  NewDown a i → Transfer i

def orig : Prog := ⟨1514572135265484187815,3029143697736276639744⟩
def B : Prog := ⟨95952240245059035091,191904444202025484288⟩
def I : Prog := ⟨269561300441537591005,539122498937926189056⟩
def J : Prog := ⟨4211895319399024851,8423789045905096704⟩
def P : Prog := ⟨42645440108915126709,85290864089789104128⟩

theorem pay {s : Nat} {p : Prog} (h : Var167.checkLeaf (49,64) p)
    (price : AutoRank.check weights522
      ⟨1514572135265484187815,3029143697736276639744,p.a,p.d⟩ = true)
    (out : ¬Union (p.at s)) (get : Get (org s)) : Transfer (p.at s) := by
  apply Var167.port h
  intro i live old eq _
  subst i
  apply get _ live old out
  rw [show org s=1514572135265484187815+
      3029143697736276639744*s by unfold org; omega]
  exact AutoRank.sound weights522
    ⟨1514572135265484187815,3029143697736276639744,p.a,p.d⟩ price s

private theorem outside_B (s : Nat) : ¬Union (B.at s) := by
  intro h
  have hh := residue h
  dsimp [B,Prog.at] at hh
  omega
private theorem outside_I (s : Nat) : ¬Union (I.at s) := by
  intro h
  have hh := residue h
  dsimp [I,Prog.at] at hh
  omega
private theorem outside_J (s : Nat) : ¬Union (J.at s) := by
  intro h
  have hh := residue h
  dsimp [J,Prog.at] at hh
  omega
private theorem outside_P (s : Nat) : ¬Union (P.at s) := by
  intro h
  have hh := residue h
  dsimp [P,Prog.at] at hh
  omega

def H : Prog := ⟨93386659532063551485,186773283746309210112⟩
private theorem outside_H (s : Nat) : ¬Union (H.at s) := by
  intro h
  have hh := residue h
  dsimp [H,Prog.at] at hh
  omega

theorem phase {i : Nat} (h : LTwoK17.Union i) : i%2048=167 := by
  rcases h with old|⟨t,rfl,_⟩
  · exact LTwoK17.phase old
  · unfold LTwoK17.org
    omega



def L : Prog := ⟨65917175223983588167551,85002596691653613846528⟩
theorem payL (s : Nat)  (get : Get (org (20351+26244*s))) : Transfer (L.at s) := by
  have supply : LiveNow (L.at s) → ¬Joint1001.Candidate (L.at s) → Transfer (L.at s) := by
    intro live old
    apply get _ live old
    · rintro (h|⟨t,e,_⟩)
      · have hh := phase h
        dsimp [L,Prog.at] at hh
        omega
      · dsimp [L,Prog.at,org] at e
        omega
    · rw [show org (20351+26244*s)=61647617964766231379617959+79496847203390844133441536*s by unfold org; omega]
      exact AutoRank.sound weights522 ⟨61647617964766231379617959,79496847203390844133441536,65917175223983588167551,85002596691653613846528⟩ (by decide +kernel) s
  have cases : (∃ w, s=0+1*w) := by
    exact ⟨s/1, by omega⟩
  rcases cases with ⟨w,rfl⟩
  · have eq : L.at (0+1*w) = (⟨65917175223983588167551,85002596691653613846528⟩ : Prog).at w := by dsimp [L,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(999999,999999)) (p:=⟨65917175223983588167551,85002596691653613846528⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old

def N : Prog := ⟨125139637339281343161835,161372117156811157536768⟩
theorem payN (s : Nat)  (get : Get (org (20351+26244*s))) : Transfer (N.at s) := by
  have supply : LiveNow (N.at s) → ¬Joint1001.Candidate (N.at s) → Transfer (N.at s) := by
    intro live old
    apply get _ live old
    · rintro (h|⟨t,e,_⟩)
      · have hh := phase h
        dsimp [N,Prog.at] at hh
        omega
      · dsimp [N,Prog.at,org] at e
        omega
    · rw [show org (20351+26244*s)=61647617964766231379617959+79496847203390844133441536*s by unfold org; omega]
      exact AutoRank.sound weights522 ⟨61647617964766231379617959,79496847203390844133441536,125139637339281343161835,161372117156811157536768⟩ (by decide +kernel) s
  have cases : (∃ w, s=0+1*w) := by
    exact ⟨s/1, by omega⟩
  rcases cases with ⟨w,rfl⟩
  · have eq : N.at (0+1*w) = (⟨125139637339281343161835,161372117156811157536768⟩ : Prog).at w := by dsimp [N,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(999999,999999)) (p:=⟨125139637339281343161835,161372117156811157536768⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old

def T : Prog := ⟨7216182075436742219104869,9305529439445841837293568⟩
theorem payT (s : Nat)  (get : Get (org (20351+26244*s))) : Transfer (T.at s) := by
  have supply : LiveNow (T.at s) → ¬Joint1001.Candidate (T.at s) → Transfer (T.at s) := by
    intro live old
    apply get _ live old
    · rintro (h|⟨t,e,_⟩)
      · have hh := phase h
        dsimp [T,Prog.at] at hh
        omega
      · dsimp [T,Prog.at,org] at e
        omega
    · rw [show org (20351+26244*s)=61647617964766231379617959+79496847203390844133441536*s by unfold org; omega]
      exact AutoRank.sound weights522 ⟨61647617964766231379617959,79496847203390844133441536,7216182075436742219104869,9305529439445841837293568⟩ (by decide +kernel) s
  have cases : (∃ w, s=0+1*w) := by
    exact ⟨s/1, by omega⟩
  rcases cases with ⟨w,rfl⟩
  · have eq : T.at (0+1*w) = (⟨7216182075436742219104869,9305529439445841837293568⟩ : Prog).at w := by dsimp [T,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(999999,999999)) (p:=⟨7216182075436742219104869,9305529439445841837293568⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old

def R : Prog := ⟨4566490219612313435527275,5888655348399321787662336⟩
theorem payR (s : Nat)  (get : Get (org (20351+26244*s))) : Transfer (R.at s) := by
  have supply : LiveNow (R.at s) → ¬Joint1001.Candidate (R.at s) → Transfer (R.at s) := by
    intro live old
    apply get _ live old
    · rintro (h|⟨t,e,_⟩)
      · have hh := phase h
        dsimp [R,Prog.at] at hh
        omega
      · dsimp [R,Prog.at,org] at e
        omega
    · rw [show org (20351+26244*s)=61647617964766231379617959+79496847203390844133441536*s by unfold org; omega]
      exact AutoRank.sound weights522 ⟨61647617964766231379617959,79496847203390844133441536,4566490219612313435527275,5888655348399321787662336⟩ (by decide +kernel) s
  have cases : (∃ w, s=0+1*w) := by
    exact ⟨s/1, by omega⟩
  rcases cases with ⟨w,rfl⟩
  · have eq : R.at (0+1*w) = (⟨4566490219612313435527275,5888655348399321787662336⟩ : Prog).at w := by dsimp [R,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(999999,999999)) (p:=⟨4566490219612313435527275,5888655348399321787662336⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old

theorem bridge (t : Nat) (g : Guard t) (get : Get (org t)) :
    Converges (3*orig.at t+2) → Converges (hi.at t) := by
  obtain ⟨s,rfl⟩ := g
  have hh : Transfer (H.at (20351+26244*s)) := pay (by decide +kernel) (by decide +kernel) (outside_H _) get
  have rr := payR s get
  have tt := payT s get
  have link := shift_meet (yp T) 54 (xp R) 47 (by decide +kernel) s
  rw [yp_at,xp_at] at link
  have c := shift_meet (yp R) 47 (xp ⟨3801116484180670798540797,4901678058638138910179328⟩) 61 (by decide +kernel) s
  have e := shift_meet (yp H) 61 hi 0 (by decide +kernel) (20351+26244*s)
  rw [xp_at,yp_at] at c
  rw [yp_at] at e
  rw [show (⟨3801116484180670798540797,4901678058638138910179328⟩ : Prog).at s = H.at (20351+26244*s) by dsimp [H,Prog.at]; omega] at c
  have ll := payL s get
  have nn := payN s get
  have a := shift_meet (xp ⟨61647617964766231379617959,79496847203390844133441536⟩) 46 (xp L) 71 (by decide +kernel) s
  have b := shift_meet (yp L) 73 (xp N) 66 (by decide +kernel) s
  have f := shift_meet (yp N) 64 (xp T) 54 (by decide +kernel) s
  rw [xp_at,xp_at] at a
  rw [yp_at,xp_at] at b f
  rw [show (⟨61647617964766231379617959,79496847203390844133441536⟩ : Prog).at s = orig.at (20351+26244*s) by dsimp [orig,Prog.at]; omega] at a
  exact fun h => e (hh (c (rr (link (tt (f (nn (b (ll (a h))))))))))
theorem route (s : Nat) (g : Guard s) (get : Get (org s)) : Transfer (org s) := by
  have bb : Transfer (B.at s) := pay (by decide +kernel) (by decide +kernel) (outside_B s) get
  have ii : Transfer (I.at s) := pay (by decide +kernel) (by decide +kernel) (outside_I s) get
  have jj : Transfer (J.at s) := pay (by decide +kernel) (by decide +kernel) (outside_J s) get
  have pp : Transfer (P.at s) := pay (by decide +kernel) (by decide +kernel) (outside_P s) get
  have r := shift_meet hi 0 (xp B) 23 (by decide +kernel) s
  have iy := shift_meet (yp B) 23 (xp I) 34 (by decide +kernel) s
  have rj := shift_meet (yp I) 34 (xp J) 28 (by decide +kernel) s
  have jp := shift_meet (yp J) 28 (xp P) 25 (by decide +kernel) s
  have pend := shift_meet (yp P) 25 (yp orig) 46 (by decide +kernel) s
  rw [xp_at] at r iy rj jp
  rw [yp_at] at iy rj jp pend
  rw [yp_at] at pend
  rw [show org s=orig.at s by rfl]
  exact fun h => pend (pp (jp (jj (rj (ii (iy (bb (r (bridge s g get h)))))))))

theorem priced (s : Nat) (g : Guard s) (ih : Below (org s)) : Transfer (org s) :=
  route s g (fun i l _ _ d => ih i l d)

theorem fresh (t : Nat) : LiveNow (org t) := by
  have f := (LR167.fresh (2+81*(131072+262144*t))).1
  rw [show LR167.a (2+81*(131072+262144*t)) = org t by dsimp [org,LR167.a]; omega] at f
  exact f

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬LTwoK17.Candidate i ∧ Candidate i) ↔
    (Extra i ∧ ¬LTwoK17.Candidate i) := by
  constructor
  · rintro ⟨_,out,old|h⟩
    · exact (out old).elim
    · exact ⟨h,out⟩
  · rintro ⟨⟨t,rfl,g⟩,out⟩
    exact ⟨fresh t,out,.inr ⟨t,rfl,g⟩⟩

private theorem candidate_split (i : Nat) (h : LTwoK17.Candidate i) :
    Joint1001.Candidate i ∨ LTwoK17.Union i := by
  simp only [LTwoK17.Candidate, LTwoK17.Union, PrefixK17.Candidate, PrefixK17.Union, PortK17.Candidate, PortK17.Union, FreeK17.Candidate, FreeK17.Union, SwitchK17.Candidate, SwitchK17.Union, XC17.Candidate, XC17.Union, LeftK17.Candidate, LeftK17.Union, SwapK17.Candidate, SwapK17.Union, ForwardK17.Candidate, ForwardK17.Union, InputK17.Candidate, InputK17.Union, HeightZero.Candidate, HeightZero.Union, HeightOne.Candidate, HeightOne.Union, HeightTwo.Candidate, HeightTwo.Union, HeightThree.Candidate, HeightThree.Union, HeightFour.Candidate, HeightFour.Union, Lodd5.Candidate, Lodd5.Union, LBridge5.Candidate, LBridge5.Union,
    PreExp6.Candidate, PreExp6.Union,
    PreExp7.Candidate, PreExp7.Union,
    PreExp18.Candidate, PreExp18.Union,
    RBridge18.Candidate, RBridge18.Union,
    Out48Sis.Candidate, Out48Sis.Union,
    Out48Exp.Candidate, Out48Exp.Union,
    Exp49.Candidate, Exp49.Union,
    Center91.Candidate, Center91.Union,
    TwoSeven.Candidate, TwoSeven.Union,
    EvenPair.Candidate, EvenPair.Union,
    Fold19.Candidate, Fold19.Union,
    Fold51.Candidate, Fold51.Union,
    Rat167.Candidate, Rat167.Union,
    Q1Return.Candidate, Q1Return.Union,
    Q167.Candidate, Q167.Union,
    Height167.Candidate, Height167.Union,
    MaskEight.Candidate, MaskEight.Union,
    Comp2635.Candidate, Comp2635.Union,
    Anchor2651.Candidate, Anchor2651.Union,
    Imb43.Candidate, Imb43.Union,
    C35.Candidate, C35.Union,
    Sign167.Candidate, Sign167.Union,
    Norm11.Candidate, Norm11.Union,
    Leaf970.Candidate, Leaf970.Union,
    Var167.Candidate, Var167.Union,
    Six167.Candidate, Six167.Union,
    WideOdd167.Candidate, WideOdd167.Union,
    Relax167.Candidate, Relax167.Union,
    Input167.Candidate, Input167.Union,
    Odd167.Candidate, Odd167.Union,
    Hold167.Candidate, Hold167.Union, Full167.Candidate] at h ⊢
  simpa only [or_assoc] using h

theorem step_iff : Rest LTwoK17.Candidate ↔ Rest Candidate := by
  constructor
  · intro prev i live outside
    exact prev i live (fun h => outside (.inl h))
  · intro rem i live outside
    by_cases h : Extra i
    · obtain ⟨t,rfl,g⟩ := h
      apply route t g
      intro j lj old out price
      apply rem j lj
      rintro (prior|later)
      · rcases candidate_split j prior with q|u
        · exact old q
        · exact out (.inl u)
      · exact out (.inr later)
    · exact rem i live (fun z => z.elim outside h)

theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate :=
  LTwoK17.remaining_iff.trans step_iff


open J22Rest20Lag3K17Bridge (Proposed)
def Rebased (i : Nat) := Candidate i ∨ Proposed i
def Previous (i : Nat) := LTwoK17.Candidate i ∨ Proposed i
theorem phaseAll {i : Nat} (h : Union i) : i%2048=167 := by
  rcases h with old|⟨t,rfl,_⟩
  · exact phase old
  · unfold org
    omega
theorem phaseJ {i : Nat} (h : Proposed i) : i%2048=1021 := by
  obtain ⟨r,w,hr,_,rfl⟩ := h
  simp [J22Rest20Lag3K17Bridge.selected] at hr
  rcases hr with rfl|rfl <;> unfold J22Rest20Lag3K17Bridge.a J22Rest20Lag3K17Bridge.ad JointGate92V7Last22Guard.edge22 <;> omega
theorem splitAll {i : Nat} (h : Candidate i) : Joint1001.Candidate i ∨ Union i := by
  rcases h with old|later
  · exact (candidate_split i old).imp_right Or.inl
  · exact .inr (.inr later)
theorem oldIff (i : Nat) : Candidate i ↔ Joint1001.Candidate i ∨ Union i := by
  unfold Candidate Union
  simp only [LTwoK17.Candidate, LTwoK17.Union, PrefixK17.Candidate, PrefixK17.Union, PortK17.Candidate, PortK17.Union, FreeK17.Candidate, FreeK17.Union, SwitchK17.Candidate, SwitchK17.Union, XC17.Candidate, XC17.Union, LeftK17.Candidate, LeftK17.Union, SwapK17.Candidate, SwapK17.Union, ForwardK17.Candidate, ForwardK17.Union, InputK17.Candidate, InputK17.Union, HeightZero.Candidate, HeightZero.Union, HeightOne.Candidate, HeightOne.Union, HeightTwo.Candidate, HeightTwo.Union, HeightThree.Candidate, HeightThree.Union, HeightFour.Candidate, HeightFour.Union, Lodd5.Candidate, Lodd5.Union, LBridge5.Candidate, LBridge5.Union,
    PreExp6.Candidate, PreExp6.Union,
    PreExp7.Candidate, PreExp7.Union,
    PreExp18.Candidate, PreExp18.Union,
    RBridge18.Candidate, RBridge18.Union,
    Out48Sis.Candidate, Out48Sis.Union,
    Out48Exp.Candidate, Out48Exp.Union,
    Exp49.Candidate, Exp49.Union,
    Center91.Candidate, Center91.Union,
    TwoSeven.Candidate, TwoSeven.Union,
    EvenPair.Candidate, EvenPair.Union,
    Fold19.Candidate, Fold19.Union,
    Fold51.Candidate, Fold51.Union,
    Rat167.Candidate, Rat167.Union,
    Q1Return.Candidate, Q1Return.Union,
    Q167.Candidate, Q167.Union,
    Height167.Candidate, Height167.Union,
    MaskEight.Candidate, MaskEight.Union,
    Comp2635.Candidate, Comp2635.Union,
    Anchor2651.Candidate, Anchor2651.Union,
    Imb43.Candidate, Imb43.Union,
    C35.Candidate, C35.Union,
    Sign167.Candidate, Sign167.Union,
    Norm11.Candidate, Norm11.Union,
    Leaf970.Candidate, Leaf970.Union,
    Var167.Candidate, Var167.Union,
    Six167.Candidate, Six167.Union,
    WideOdd167.Candidate, WideOdd167.Union,
    Relax167.Candidate, Relax167.Union,
    Input167.Candidate, Input167.Union,
    Odd167.Candidate, Odd167.Union,
    Hold167.Candidate, Hold167.Union, Full167.Candidate]
  simp only [or_assoc]

theorem port715 (rem : Rest Rebased) (w : Nat) (p : Prog)
    (ck : Var167.checkLeaf (49,64) p) (ph : p.at w%2048=715) : Transfer (p.at w) := by
  apply Var167.port ck
  rintro i live old rfl _
  apply rem _ live
  rintro (c|j)
  · rcases splitAll c with h|h
    · exact old h
    · have := phaseAll h
      omega
  · have := phaseJ j
    omega
theorem restoreJ (rem : Rest Rebased) : Rest Candidate := by
  intro i live out
  by_cases h : Proposed i
  · obtain ⟨r,w,hr,g,rfl⟩ := h
    apply J22Rest20Lag3K17Bridge.route r w hr g
    simp [J22Rest20Lag3K17Bridge.selected] at hr
    rcases hr with rfl|rfl
    · rw [show J22Rest20Lag3K17Bridge.p 276=757314864032766667 by decide +kernel]
      exact port715 rem w ⟨757314864032766667,2807929681968365568⟩ (by decide +kernel) (by dsimp [Prog.at]; omega)
    · rw [show J22Rest20Lag3K17Bridge.p 756=2073531902455438027 by decide +kernel]
      exact port715 rem w ⟨2073531902455438027,2807929681968365568⟩ (by decide +kernel) (by dsimp [Prog.at]; omega)

  · exact rem i live (fun e => e.elim out h)
theorem active_iff : CollatzResidualBase0Rank0P53J22K17.Remaining0 ↔ Rest Rebased := by
  constructor
  · intro old i live out
    apply old _ live
    rintro (j|j)
    · apply out
      left
      exact (oldIff i).mpr (.inl j)
    · exact out (.inr j)
  · intro rem
    exact CollatzResidualBase0Rank0P53J22K17.remaining_iff.mp (remaining_iff.mpr (restoreJ rem))
theorem net (i : Nat) :
    (LiveNow i ∧ ¬Previous i ∧ Rebased i) ↔ Extra i ∧ ¬LTwoK17.Candidate i := by
  constructor
  · rintro ⟨_,out,(old|e)|j⟩
    · exact (out (.inl old)).elim
    · exact ⟨e,fun h => out (.inl h)⟩
    · exact (out (.inr j)).elim
  · rintro ⟨e,out⟩
    refine ⟨((exact_delta i).mpr ⟨e,out⟩).1,?_,.inl (.inr e)⟩
    rintro (old|j)
    · exact out old
    · have pj := phaseJ j
      have pu := phaseAll (.inr e)
      omega
theorem active_delta (i : Nat) :
    (LiveNow i ∧ ¬J22Rest20Lag3K17Bridge.Cut i ∧ Rebased i) ↔
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Union i) := by
  constructor
  · rintro ⟨l,out,c|j⟩
    · rcases splitAll c with j|u
      · exact (out (.inl j)).elim
      · exact ⟨l,fun h => out (.inl h),u⟩
    · exact (out (.inr j)).elim
  · rintro ⟨l,out,u⟩
    refine ⟨l,?_,.inl ?_⟩
    · rintro (old|j)
      · exact out old
      · have p := phaseJ j
        have q := phaseAll u
        omega
    · exact (oldIff i).mpr (.inr u)
end LNewK17
