import ForwardK17
namespace SwapK17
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
def Domain (s : Nat) := (∃ w, s=2+3*w) ∨ (∃ w, s=1+9*w) ∨ (∃ w, s=4+9*w) ∨ (∃ w, s=7+27*w) ∨ (∃ w, s=16+27*w)
def Guard (t : Nat) := ¬InputK17.Guard t ∧ ∃ s, t=2+3*s ∧ Domain s
def Extra (i : Nat) := ∃ t, i=org t ∧ Guard t
def Candidate (i : Nat) := ForwardK17.Candidate i ∨ Extra i
def Union (i : Nat) := ForwardK17.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,rfl,_⟩
  · exact ForwardK17.residue old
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

theorem phase {i : Nat} (h : ForwardK17.Union i) : i%2048=167 := by
  rcases h with (((((((((((((((((((((((((((((((((((((((h|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨r,_,t,rfl⟩)|⟨r,_,t,rfl⟩)|⟨t,rfl⟩)|⟨r,t,_,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,_,rfl⟩)|⟨t,_,rfl⟩)|⟨t,_,rfl⟩)|⟨t,_,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl,_⟩)|⟨t,rfl,_⟩)|⟨t,rfl,_⟩)|⟨t,rfl,_⟩)|⟨t,rfl,_⟩)|⟨t,rfl,_⟩)|⟨t,rfl,_⟩)|⟨t,rfl,_⟩)|⟨t,rfl,_⟩)|⟨t,rfl,_⟩)|⟨t,rfl,_⟩)|⟨t,rfl,_⟩)|⟨t,rfl,_⟩
  · obtain ⟨n,rfl⟩ := (Full167.parametrization i).mp h
    unfold Exit167.a
    omega
  · dsimp only [Hold167.org, Exit167.a]; omega
  · dsimp only [Odd167.org, Exit167.a]; omega
  · dsimp only [Input167.org, Exit167.a]; omega
  · dsimp only [Relax167.org, Exit167.a]; omega
  · dsimp only [WideOdd167.org, Exit167.a]; omega
  · dsimp only [Six167.org, Exit167.a]; omega
  · dsimp only [Var167.org, Exit167.a]; omega
  · dsimp only [Leaf970.org, Exit167.a]; omega
  · dsimp only [Norm11.org, Exit167.a]; omega
  · dsimp only [Sign167.org, Exit167.a]; omega
  · dsimp only [C35.org, Exit167.a]; omega
  · dsimp only [Imb43.org, Exit167.a]; omega
  · dsimp only [Anchor2651.org, Exit167.a]; omega
  · dsimp only [Comp2635.org, Exit167.a]; omega
  · dsimp only [MaskEight.org, Var167.org, Exit167.a]; omega
  · dsimp only [Height167.org, Var167.org, Exit167.a]; omega
  · dsimp only [Q167.org, Var167.org, Exit167.a]; omega
  · dsimp only [Q1Return.org, Var167.org, Exit167.a]; omega
  · dsimp only [Rat167.org, Var167.org, Exit167.a]; omega
  · dsimp only [Fold51.org, Var167.org, Exit167.a]; omega
  · dsimp only [Fold19.org, Var167.org, Exit167.a]; omega
  · dsimp only [EvenPair.org, Var167.org, Exit167.a]; omega
  · dsimp only [TwoSeven.org, Var167.org, Exit167.a]; omega
  · dsimp only [Center91.org, Var167.org, Exit167.a]; omega
  · dsimp only [Exp49.org, Exit167.a]; omega
  · dsimp only [Out48Exp.org]; omega
  · dsimp only [Out48Sis.org]; omega
  · dsimp only [RBridge18.org]; omega
  · dsimp only [PreExp18.org]; omega
  · dsimp only [PreExp7.org]; omega
  · dsimp only [PreExp6.org]; omega
  · dsimp only [LBridge5.org]; omega
  · dsimp only [Lodd5.org, LBridge5.org]; omega
  · dsimp only [HeightFour.org, LBridge5.org]; omega
  · dsimp only [HeightThree.org, LBridge5.org]; omega
  · dsimp only [HeightTwo.org, LBridge5.org]; omega
  · dsimp only [HeightOne.org, LBridge5.org]; omega
  · dsimp only [HeightZero.org, LBridge5.org]; omega
  · dsimp only [InputK17.org]; omega
  · dsimp only [ForwardK17.org]; omega

def G : Prog := ⟨61489149237818202035,73786976294838206464⟩
theorem payG (s : Nat) (dom : Domain s) (get : Get (org (2+3*s))) : Transfer (G.at s) := by
  have supply : LiveNow (G.at s) → ¬Joint1001.Candidate (G.at s) → Transfer (G.at s) := by
    intro live old
    apply get _ live old
    · rintro (h|⟨t,e,_⟩)
      · have hh := phase h
        dsimp [G,Prog.at] at hh
        omega
      · dsimp [G,Prog.at,org] at e
        omega
    · rw [show org (2+3*s)=7572859530738037467303+9087431093208829919232*s by unfold org; omega]
      exact AutoRank.sound weights522 ⟨7572859530738037467303,9087431093208829919232,61489149237818202035,73786976294838206464⟩ (by decide +kernel) s
  rcases dom with ⟨w,rfl⟩|⟨w,rfl⟩|⟨w,rfl⟩|⟨w,rfl⟩|⟨w,rfl⟩
  · have eq : G.at (2+3*w) = (⟨209063101827494614963,221360928884514619392⟩ : Prog).at w := by dsimp [G,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(49,64)) (p:=⟨209063101827494614963,221360928884514619392⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old
  · have eq : G.at (1+9*w) = (⟨135276125532656408499,664082786653543858176⟩ : Prog).at w := by dsimp [G,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(49,64)) (p:=⟨135276125532656408499,664082786653543858176⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old
  · have eq : G.at (4+9*w) = (⟨356637054417171027891,664082786653543858176⟩ : Prog).at w := by dsimp [G,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(49,64)) (p:=⟨356637054417171027891,664082786653543858176⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old
  · have eq : G.at (7+27*w) = (⟨577997983301685647283,1992248359960631574528⟩ : Prog).at w := by dsimp [G,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(49,64)) (p:=⟨577997983301685647283,1992248359960631574528⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old
  · have eq : G.at (16+27*w) = (⟨1242080769955229505459,1992248359960631574528⟩ : Prog).at w := by dsimp [G,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(49,64)) (p:=⟨1242080769955229505459,1992248359960631574528⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old

theorem bridge (t : Nat) (g : Guard t) (get : Get (org t)) :
    Converges (mid.at t) → Converges (hi.at t) := by
  obtain ⟨s,rfl,dom⟩ := g.2
  have gg := payG s dom get
  have hh : Transfer (H.at (2+3*s)) := pay (by decide +kernel) (by decide +kernel) (outside_H _) get
  have b := shift_meet ⟨273547483174050453323,328256967394537077627⟩ 0 (xp G) 66 (by decide +kernel) s
  have c := shift_meet (yp G) 66 (xp ⟨466933227024681971709,560319851238927630336⟩) 61 (by decide +kernel) s
  have e := shift_meet (yp H) 61 hi 0 (by decide +kernel) (2+3*s)
  rw [xp_at] at b c
  rw [yp_at] at c e
  have b0 : (⟨273547483174050453323,328256967394537077627⟩ : Prog).at s = mid.at (2+3*s) := by dsimp [mid,Prog.at]; omega
  have c0 : (⟨466933227024681971709,560319851238927630336⟩ : Prog).at s = H.at (2+3*s) := by dsimp [H,Prog.at]; omega
  rw [b0] at b
  rw [c0] at c
  exact fun h => e (hh (c (gg (b h))))

theorem route (s : Nat) (g : Guard s) (get : Get (org s)) : Transfer (org s) := by
  have bb : Transfer (B.at s) := pay (by decide +kernel) (by decide +kernel) (outside_B s) get
  have ii : Transfer (I.at s) := pay (by decide +kernel) (by decide +kernel) (outside_I s) get
  have jj : Transfer (J.at s) := pay (by decide +kernel) (by decide +kernel) (outside_J s) get
  have pp : Transfer (P.at s) := pay (by decide +kernel) (by decide +kernel) (outside_P s) get
  have a := shift_meet (xp orig) 46 mid 0 (by decide +kernel) s
  have r := shift_meet hi 0 (xp B) 23 (by decide +kernel) s
  have iy := shift_meet (yp B) 23 (xp I) 34 (by decide +kernel) s
  have rj := shift_meet (yp I) 34 (xp J) 28 (by decide +kernel) s
  have jp := shift_meet (yp J) 28 (xp P) 25 (by decide +kernel) s
  have pend := shift_meet (yp P) 25 (yp orig) 46 (by decide +kernel) s
  rw [xp_at] at a r iy rj jp
  rw [yp_at] at iy rj jp pend
  rw [yp_at] at pend
  rw [show org s=orig.at s by rfl]
  exact fun h => pend (pp (jp (jj (rj (ii (iy (bb (r (bridge s g get (a h))))))))))

theorem priced (s : Nat) (g : Guard s) (ih : Below (org s)) : Transfer (org s) :=
  route s g (fun i l _ _ d => ih i l d)

theorem fresh (t : Nat) : LiveNow (org t) := by
  have f := (LR167.fresh (2+81*(131072+262144*t))).1
  rw [show LR167.a (2+81*(131072+262144*t)) = org t by dsimp [org,LR167.a]; omega] at f
  exact f

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬ForwardK17.Candidate i ∧ Candidate i) ↔
    (Extra i ∧ ¬ForwardK17.Candidate i) := by
  constructor
  · rintro ⟨_,out,old|h⟩
    · exact (out old).elim
    · exact ⟨h,out⟩
  · rintro ⟨⟨t,rfl,g⟩,out⟩
    exact ⟨fresh t,out,.inr ⟨t,rfl,g⟩⟩

private theorem candidate_split (i : Nat) (h : ForwardK17.Candidate i) :
    Joint1001.Candidate i ∨ ForwardK17.Union i := by
  simp only [ForwardK17.Candidate, ForwardK17.Union, InputK17.Candidate, InputK17.Union, HeightZero.Candidate, HeightZero.Union, HeightOne.Candidate, HeightOne.Union, HeightTwo.Candidate, HeightTwo.Union, HeightThree.Candidate, HeightThree.Union, HeightFour.Candidate, HeightFour.Union, Lodd5.Candidate, Lodd5.Union, LBridge5.Candidate, LBridge5.Union,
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

theorem step_iff : Rest ForwardK17.Candidate ↔ Rest Candidate := by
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
  ForwardK17.remaining_iff.trans step_iff

end SwapK17
