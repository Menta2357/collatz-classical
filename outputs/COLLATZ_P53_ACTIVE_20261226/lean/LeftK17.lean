import SwapK17
namespace LeftK17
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
def Domain (s : Nat) := (∃ w, s=0+3*w) ∨ (∃ w, s=1+9*w) ∨ (∃ w, s=4+9*w) ∨ (∃ w, s=7+27*w) ∨ (∃ w, s=25+27*w)
def Guard (t : Nat) := ¬InputK17.Guard t ∧ ∃ s, t=2+9*s ∧ Domain s
def Extra (i : Nat) := ∃ t, i=org t ∧ Guard t
def Candidate (i : Nat) := SwapK17.Candidate i ∨ Extra i
def Union (i : Nat) := SwapK17.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,rfl,_⟩
  · exact SwapK17.residue old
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

theorem phase {i : Nat} (h : SwapK17.Union i) : i%2048=167 := by
  rcases h with old|⟨t,rfl,_⟩
  · exact SwapK17.phase old
  · unfold SwapK17.org
    omega

def G : Prog := ⟨40992766158545468023,147573952589676412928⟩
theorem payG (s : Nat) (dom : Domain s) (get : Get (org (2+9*s))) : Transfer (G.at s) := by
  have supply : LiveNow (G.at s) → ¬Joint1001.Candidate (G.at s) → Transfer (G.at s) := by
    intro live old
    apply get _ live old
    · rintro (h|⟨t,e,_⟩)
      · have hh := phase h
        dsimp [G,Prog.at] at hh
        omega
      · dsimp [G,Prog.at,org] at e
        omega
    · rw [show org (2+9*s)=7572859530738037467303+27262293279626489757696*s by unfold org; omega]
      exact AutoRank.sound weights522 ⟨7572859530738037467303,27262293279626489757696,40992766158545468023,147573952589676412928⟩ (by decide +kernel) s
  rcases dom with ⟨w,rfl⟩|⟨w,rfl⟩|⟨w,rfl⟩|⟨w,rfl⟩|⟨w,rfl⟩
  · have eq : G.at (0+3*w) = (⟨40992766158545468023,442721857769029238784⟩ : Prog).at w := by dsimp [G,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(49,64)) (p:=⟨40992766158545468023,442721857769029238784⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old
  · have eq : G.at (1+9*w) = (⟨188566718748221880951,1328165573307087716352⟩ : Prog).at w := by dsimp [G,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(49,64)) (p:=⟨188566718748221880951,1328165573307087716352⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old
  · have eq : G.at (4+9*w) = (⟨631288576517251119735,1328165573307087716352⟩ : Prog).at w := by dsimp [G,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(49,64)) (p:=⟨631288576517251119735,1328165573307087716352⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old
  · have eq : G.at (7+27*w) = (⟨1074010434286280358519,3984496719921263149056⟩ : Prog).at w := by dsimp [G,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(49,64)) (p:=⟨1074010434286280358519,3984496719921263149056⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old
  · have eq : G.at (25+27*w) = (⟨3730341580900455791223,3984496719921263149056⟩ : Prog).at w := by dsimp [G,Prog.at]; omega
    rw [eq] at supply ⊢
    apply Var167.port (r:=(49,64)) (p:=⟨3730341580900455791223,3984496719921263149056⟩) (w:=w) (by decide +kernel)
    rintro i live old rfl _
    exact supply live old

theorem bridge (t : Nat) (g : Guard t) (get : Get (org t)) :
    Converges (3*orig.at t+2) → Converges (hi.at t) := by
  obtain ⟨s,rfl,dom⟩ := g.2
  have gg := payG s dom get
  have hh : Transfer (H.at (2+9*s)) := pay (by decide +kernel) (by decide +kernel) (outside_H _) get
  have b := shift_meet (xp ⟨7572859530738037467303,27262293279626489757696⟩) 5 (xp G) 26 (by decide +kernel) s
  have c := shift_meet (yp G) 67 (xp ⟨466933227024681971709,1680959553716782891008⟩) 61 (by decide +kernel) s
  have e := shift_meet (yp H) 61 hi 0 (by decide +kernel) (2+9*s)
  rw [xp_at] at b c
  rw [xp_at] at b
  rw [yp_at] at c e
  have b0 : (⟨7572859530738037467303,27262293279626489757696⟩ : Prog).at s = orig.at (2+9*s) := by dsimp [orig,Prog.at]; omega
  have c0 : (⟨466933227024681971709,1680959553716782891008⟩ : Prog).at s = H.at (2+9*s) := by dsimp [H,Prog.at]; omega
  rw [b0] at b
  rw [c0] at c
  exact fun h => e (hh (c (gg (b h))))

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
    (LiveNow i ∧ ¬SwapK17.Candidate i ∧ Candidate i) ↔
    (Extra i ∧ ¬SwapK17.Candidate i) := by
  constructor
  · rintro ⟨_,out,old|h⟩
    · exact (out old).elim
    · exact ⟨h,out⟩
  · rintro ⟨⟨t,rfl,g⟩,out⟩
    exact ⟨fresh t,out,.inr ⟨t,rfl,g⟩⟩

private theorem candidate_split (i : Nat) (h : SwapK17.Candidate i) :
    Joint1001.Candidate i ∨ SwapK17.Union i := by
  simp only [SwapK17.Candidate, SwapK17.Union, ForwardK17.Candidate, ForwardK17.Union, InputK17.Candidate, InputK17.Union, HeightZero.Candidate, HeightZero.Union, HeightOne.Candidate, HeightOne.Union, HeightTwo.Candidate, HeightTwo.Union, HeightThree.Candidate, HeightThree.Union, HeightFour.Candidate, HeightFour.Union, Lodd5.Candidate, Lodd5.Union, LBridge5.Candidate, LBridge5.Union,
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

theorem step_iff : Rest SwapK17.Candidate ↔ Rest Candidate := by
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
  SwapK17.remaining_iff.trans step_iff

end LeftK17
