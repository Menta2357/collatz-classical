import HeightZero
namespace InputK17
open Mask167 RankedUnion
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Balance (Live NewDown weights522)
open Phase85Unweighted
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem adaptive (h u m : Nat) (eq : u+1=2^h*m) (ok : 3^h*m%4=3) :
    Converges u → Converges (3*u+2) := by
  induction h generalizing u m with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at eq ok
    have z := shift_meet ⟨2,4⟩ 2 ⟨8,12⟩ 2 (by decide +kernel) (u/4)
    dsimp [Prog.at] at z
    rwa [show 8+12*(u/4)=3*u+2 by omega, show 2+4*(u/4)=u by omega] at z
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at eq ok
    rw [show 2^h*(2*m)=2*(2^h*m) by ac_rfl] at eq
    have step := ih (3*(u/2)+2) (3*m) (by
      rw [show 2^h*(3*m)=3*(2^h*m) by ac_rfl]
      omega) ok
    have l := shift_meet ⟨8,9⟩ 0 ⟨5,6⟩ 1 (by decide +kernel) (u/2)
    have r := shift_meet ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) (u/2)
    dsimp [Prog.at] at l r
    rw [show 5+6*(u/2)=3*u+2 by omega,
        show 8+9*(u/2)=3*(3*(u/2)+2)+2 by omega] at l
    rw [show 1+2*(u/2)=u by omega, show 2+3*(u/2)=3*(u/2)+2 by omega] at r
    exact fun a => l (step (r a))

def org (t : Nat) := 1514572135265484187815+3029143697736276639744*t
def mid : Prog := ⟨54709504911025734905,109418989131512359209⟩
def hi : Prog := ⟨164128514733077204717,328256967394537077627⟩
def Guard (t : Nat) := ∃ h m : Nat, mid.at t+1=2^h*m ∧ 3^h*m%4=3
theorem bridge (t : Nat) (g : Guard t) : Converges (mid.at t) → Converges (hi.at t) := by
  obtain ⟨h,m,e,r⟩ := g
  rw [show hi.at t=3*mid.at t+2 by dsimp [mid,hi,Prog.at]; omega]
  exact adaptive _ _ _ e r

def Extra (i : Nat) := ∃ t, i=org t ∧ Guard t
def Candidate (i : Nat) := HeightZero.Candidate i ∨ Extra i
def Union (i : Nat) := HeightZero.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,rfl,_⟩
  · exact HeightZero.residue old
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
  exact fun h => pend (pp (jp (jj (rj (ii (iy (bb (r (bridge s g (a h))))))))))

theorem priced (s : Nat) (g : Guard s) (ih : Below (org s)) : Transfer (org s) :=
  route s g (fun i l _ _ d => ih i l d)

theorem fresh (t : Nat) : LiveNow (org t) := by
  have f := (LR167.fresh (2+81*(131072+262144*t))).1
  rw [show LR167.a (2+81*(131072+262144*t)) = org t by dsimp [org,LR167.a]; omega] at f
  exact f

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬HeightZero.Candidate i ∧ Candidate i) ↔
    (Extra i ∧ ¬HeightZero.Candidate i) := by
  constructor
  · rintro ⟨_,out,old|h⟩
    · exact (out old).elim
    · exact ⟨h,out⟩
  · rintro ⟨⟨t,rfl,g⟩,out⟩
    exact ⟨fresh t,out,.inr ⟨t,rfl,g⟩⟩

private theorem candidate_split (i : Nat) (h : HeightZero.Candidate i) :
    Joint1001.Candidate i ∨ HeightZero.Union i := by
  simp only [HeightZero.Candidate, HeightZero.Union, HeightOne.Candidate, HeightOne.Union, HeightTwo.Candidate, HeightTwo.Union, HeightThree.Candidate, HeightThree.Union, HeightFour.Candidate, HeightFour.Union, Lodd5.Candidate, Lodd5.Union, LBridge5.Candidate, LBridge5.Union,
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

theorem step_iff : Rest HeightZero.Candidate ↔ Rest Candidate := by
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
  HeightZero.remaining_iff.trans step_iff

end InputK17
