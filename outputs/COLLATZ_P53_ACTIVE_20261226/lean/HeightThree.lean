import HeightFour
namespace HeightThree
open Mask167 RankedUnion
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Balance (Live NewDown weights522)
open Phase85Unweighted
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

def org := LBridge5.org
def R := LBridge5.R
def Guard (t : Nat) := ∃ s, t=11+16*s
theorem height (t : Nat) : Guard t ↔ R t %16=8 := by
  unfold Guard R LBridge5.R
  rw [Nat.add_mod, Nat.mul_mod]
  change (∃ s, t=11+16*s) ↔ (13+1*(t%16)%16)%16=8
  simp only [Nat.one_mul, Nat.mod_mod]
  constructor
  · rintro ⟨s,rfl⟩
    omega
  · intro h
    exact ⟨t/16,by omega⟩

theorem disjoint (t : Nat) (g : Guard t) :
    ¬HeightFour.Guard t ∧ ¬Lodd5.Guard t ∧ ¬LBridge5.Guard t ∧ ¬PreExp6.Guard t ∧ ¬PreExp7.Guard t ∧
    ¬PreExp18.Guard t := by
  obtain ⟨s,rfl⟩ := g
  constructor
  · rintro ⟨v,e⟩
    omega
  constructor
  · rintro ⟨v,e⟩
    omega
  constructor
  · rintro ⟨v,e⟩
    omega
  constructor
  · rintro ⟨v,e⟩
    omega
  constructor
  · rintro ⟨v,e⟩
    omega
  · rintro ⟨v,e⟩
    omega

theorem overlap (t : Nat) (g : Guard t) :
    RBridge18.Guard t ↔ J22Q0Return.GoodQ (RBridge18.R t) := by
  obtain ⟨s,rfl⟩ := g
  constructor
  · intro h
    rcases h with h|h|h|h
    · obtain ⟨v,n,d,e,_⟩ := h
      unfold RBridge18.R at e
      omega
    · obtain ⟨v,n,d,e,_⟩ := h
      unfold RBridge18.R at e
      omega
    · obtain ⟨v,n,d,e,_⟩ := h
      unfold RBridge18.R at e
      omega
    · exact h
  · exact fun h => .inr (.inr (.inr h))

def Extra (i : Nat) := ∃ t, i=org t ∧ Guard t
def Candidate (i : Nat) := HeightFour.Candidate i ∨ Extra i
def Union (i : Nat) := HeightFour.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,rfl,_⟩
  · exact HeightFour.residue old
  · unfold org LBridge5.org
    omega

def Get (a : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
  NewDown a i → Transfer i

def orig : Prog := ⟨69670305334331708582055,96932598327560852471808⟩
def rp : Prog := ⟨139813153353891878728,194522647344910860816⟩
def nineR : Prog := ⟨1258318380185026908554,1750703826104197747344⟩

def B : Prog := ⟨4413802234790632431571,6140942214464815497216⟩
def I : Prog := ⟨12399817526544876844765,17251919966013638049792⟩
def J : Prog := ⟨193747148852263700691,269561249468963094528⟩
def P : Prog := ⟨1961689882129169969589,2729307650873251332096⟩

theorem formula (s : Nat) :
    531441 * B.at s = 16777216 * rp.at s + 1062563 ∧
    387420489 * I.at s + 10431245819 = 34359738368 * rp.at s := by
  dsimp [Prog.at,B,I,rp]
  omega

theorem pay {s : Nat} {p : Prog} (h : Var167.checkLeaf (49,64) p)
    (price : AutoRank.check weights522
      ⟨69670305334331708582055,96932598327560852471808,p.a,p.d⟩ = true)
    (out : ¬Union (p.at s)) (get : Get (org (11+16*s))) : Transfer (p.at s) := by
  apply Var167.port h
  intro i live old eq _
  subst i
  apply get _ live old out
  rw [show org (11+16*s)=69670305334331708582055+
      96932598327560852471808*s by unfold org LBridge5.org; omega]
  exact AutoRank.sound weights522
    ⟨69670305334331708582055,96932598327560852471808,p.a,p.d⟩ price s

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

theorem route (s : Nat) (get : Get (org (11+16*s))) : Transfer (org (11+16*s)) := by
  have bb : Transfer (B.at s) := pay (by decide +kernel) (by decide +kernel) (outside_B s) get
  have ii : Transfer (I.at s) := pay (by decide +kernel) (by decide +kernel) (outside_I s) get
  have jj : Transfer (J.at s) := pay (by decide +kernel) (by decide +kernel) (outside_J s) get
  have pp : Transfer (P.at s) := pay (by decide +kernel) (by decide +kernel) (outside_P s) get
  have a := shift_meet (xp orig) 47 nineR 0 (by decide +kernel) s
  have r := shift_meet nineR 3 (xp B) 27 (by decide +kernel) s
  have iy := shift_meet (yp B) 27 (xp I) 38 (by decide +kernel) s
  have ir := shift_meet (yp I) 35 rp 0 (by decide +kernel) s
  have rj := shift_meet rp 0 (xp J) 29 (by decide +kernel) s
  have jp := shift_meet (yp J) 29 (xp P) 26 (by decide +kernel) s
  have pend := shift_meet (yp P) 26 (yp orig) 47 (by decide +kernel) s
  rw [xp_at] at a r iy rj jp
  rw [yp_at] at iy ir jp pend
  rw [yp_at] at pend
  rw [show org (11+16*s)=orig.at s by dsimp [org,LBridge5.org,orig,Prog.at]; omega]
  exact fun h => pend (pp (jp (jj (rj (ir (ii (iy (bb (r (a h))))))))))

theorem priced (s : Nat) (ih : Below (org (11+16*s))) :
    Transfer (org (11+16*s)) :=
  route s (fun i l _ _ d => ih i l d)

theorem fresh (t : Nat) : LiveNow (org t) := LBridge5.fresh t

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬HeightFour.Candidate i ∧ Candidate i) ↔
    (Extra i ∧ ¬HeightFour.Candidate i) := by
  constructor
  · rintro ⟨_,out,old|h⟩
    · exact (out old).elim
    · exact ⟨h,out⟩
  · rintro ⟨⟨t,rfl,g⟩,out⟩
    exact ⟨fresh t,out,.inr ⟨t,rfl,g⟩⟩

private theorem candidate_split (i : Nat) (h : HeightFour.Candidate i) :
    Joint1001.Candidate i ∨ HeightFour.Union i := by
  simp only [HeightFour.Candidate, HeightFour.Union, Lodd5.Candidate, Lodd5.Union, LBridge5.Candidate, LBridge5.Union,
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

theorem step_iff : Rest HeightFour.Candidate ↔ Rest Candidate := by
  constructor
  · intro prev i live outside
    exact prev i live (fun h => outside (.inl h))
  · intro rem i live outside
    by_cases h : Extra i
    · obtain ⟨t,rfl,g⟩ := h
      obtain ⟨s,rfl⟩ := g
      apply route s
      intro j lj old out price
      apply rem j lj
      rintro (prior|later)
      · rcases candidate_split j prior with q|u
        · exact old q
        · exact out (.inl u)
      · exact out (.inr later)
    · exact rem i live (fun z => z.elim outside h)

theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate :=
  HeightFour.remaining_iff.trans step_iff

end HeightThree
