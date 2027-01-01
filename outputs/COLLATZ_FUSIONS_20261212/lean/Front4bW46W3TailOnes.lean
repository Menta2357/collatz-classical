import Front4bW46W3TailHigh

namespace CollatzCharacterBridge.Front4bW46W3TailOnes

open A2CertifiedLanding (Descended)
open FixedSourceRun (Ones ones_balanced)
open StagedCylinder (Segment compose)

set_option maxHeartbeats 400000

def OnesPhase (N x : Nat) : Prop := N≤x ∧ x%2=1 ∧ x%9=8

private theorem onesPhase {x h : Nat} (phase : x%9=8) (run : Ones x h) :
    orbit x h%9=8 := by
  induction h with
  | zero => exact phase
  | succ h ih =>
    have prior := ih (fun i hi => run i (by omega))
    have edge := run h (by omega)
    omega

private theorem periodPower (q : Nat) : ((2:Nat)^18)^q%27=1 := by
  rw [Nat.pow_mod]
  change (1:Nat)^q%27=1
  simp

private theorem powerResidue (a : Nat) : (2:Nat)^a%27=2^(a%18)%27 := by
  let q := a/18
  let r := a%18
  have split : a=18*q+r := by
    have formula := Nat.mod_add_div a 18
    dsimp only [q,r]
    omega
  calc
    _ = (2:Nat)^(18*q+r)%27 := congrArg (fun v : Nat => (2:Nat)^v%27) split
    _ = _ := by
      rw [Nat.pow_add 2 (18*q) r,Nat.pow_mul 2 18 q,Nat.mul_mod,periodPower,Nat.one_mul,Nat.mod_mod]

/-- The physical terminal lies in the indicated exact ternary phase.
    The phase conclusion is independent of the height inequality. -/
theorem renewalPhase {x Y h a : Nat} (phase : x%9=8) (run : Ones x h)
    (tail : Segment (orbit x h) Y 1 a 1) (residue : a%18=7 ∨ a%18=13) :
    ((a%18=7 ∧ Y%27=8) ∨ (a%18=13 ∧ Y%27=17)) ∧
      Y%9=8 ∧ 9 ∣ Y+1 ∧ ¬27 ∣ Y+1 := by
  have phaseO := onesPhase phase run
  have modBook := congrArg (fun v : Nat => v%27) tail.book
  change (2^a*Y)%27=(3*orbit x h+1)%27 at modBook
  have rhs : (3*orbit x h+1)%27=25 := by omega
  rw [Nat.mul_mod (2^a) Y 27,powerResidue,rhs] at modBook
  have exactPhase : (a%18=7 ∧ Y%27=8) ∨ (a%18=13 ∧ Y%27=17) := by
    rcases residue with left | right
    · rw [left] at modBook
      change (20*(Y%27))%27=25 at modBook
      exact Or.inl ⟨left,by omega⟩
    · rw [right] at modBook
      change (11*(Y%27))%27=25 at modBook
      exact Or.inr ⟨right,by omega⟩
  refine ⟨exactPhase,?_⟩
  rcases exactPhase with ⟨_,r⟩ | ⟨_,r⟩
  · exact ⟨by omega,Nat.dvd_of_mod_eq_zero (by omega),fun divides => by
      have eq := Nat.mod_eq_zero_of_dvd divides
      omega⟩
  · exact ⟨by omega,Nat.dvd_of_mod_eq_zero (by omega),fun divides => by
      have eq := Nat.mod_eq_zero_of_dvd divides
      omega⟩

/-- The shifted ledger for a physical run of ones followed by one return,
    written with addition on both sides. -/
theorem renewalBalance {x Y h a : Nat} (run : Ones x h)
    (tail : Segment (orbit x h) Y 1 a 1) :
    2^(h+a)*Y+2^(h+1)=3^(h+1)*(x+1) := by
  have book : 2^a*Y=3*orbit x h+1 := tail.book
  calc
    _ = 2^h*(2^a*Y+2) := by
      rw [Nat.pow_add 2 h a,Nat.pow_succ 2 h,Nat.mul_add,Nat.mul_assoc]
    _ = 2^h*(3*(orbit x h+1)) := by
      rw [book,Nat.mul_add 3 (orbit x h) 1,Nat.mul_one]
    _ = 3*(2^h*(orbit x h+1)) := by ac_rfl
    _ = 3*(3^h*(x+1)) := by rw [ones_balanced x h run]
    _ = _ := by rw [Nat.pow_succ]; ac_rfl

private theorem dropOfMargin {x Y M D C : Nat} (floor : 32≤x) (positive : 0<D)
    (book : D*Y+C=M*(x+1)) (price : 32*M≤31*D) : Y<x := by
  have margin : 31*(x+1)<32*x := by omega
  have decrease : (32*D)*Y<(32*D)*x := calc
    _ = 32*(D*Y) := by ac_rfl
    _ ≤ 32*(D*Y+C) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    _ = (32*M)*(x+1) := by rw [book]; ac_rfl
    _ ≤ (31*D)*(x+1) := Nat.mul_le_mul_right _ price
    _ = D*(31*(x+1)) := by ac_rfl
    _ < D*(32*x) := Nat.mul_lt_mul_of_pos_left margin positive
    _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left decrease

private theorem finish {N x Y j S B : Nat} (phase : Y%9=8) (less : Y<x)
    (history : Segment N Y j S B) (live : 0<j) :
    Descended N ∨ (OnesPhase N Y ∧ Y-N<x-N) := by
  have bits : 0<Y ∧ Y%2=1 := by
    rw [←A2Header.physical_endpoint history.physical,show j=(j-1)+1 by omega]
    exact ⟨step_pos _,step_odd _⟩
  by_cases lower : Y<N
  · exact Or.inl ⟨Y,j,S,B,bits.1,bits.2,lower,history⟩
  · have above : N≤Y := Nat.le_of_not_gt lower
    exact Or.inr ⟨⟨above,bits.2,phase⟩,Nat.sub_lt_sub_right above less⟩

/-- The stated dyadic margin contracts a physical ones renewal, keeps
    its original book, and either descends or reduces the phase rank. -/
theorem afterOnesRenewal {N x Y j S B h a : Nat} (floor : 32≤x) (phase : OnesPhase N x)
    (origin : Segment N x j S B) (run : Ones x h)
    (tail : Segment (orbit x h) Y 1 a 1) (residue : a%18=7 ∨ a%18=13)
    (price : 32*3^(h+1)≤31*2^(h+a)) :
    Segment N Y (j+h+1) (S+h+a)
      (3*(3^h*B+2^S*(3^h-2^h))+2^(S+h)) ∧ Y<x ∧
      ((a%18=7 ∧ Y%27=8) ∨ (a%18=13 ∧ Y%27=17)) ∧
      (Descended N ∨ (OnesPhase N Y ∧ Y-N<x-N)) := by
  obtain ⟨exactPhase,phaseY,_,_⟩ := renewalPhase phase.2.2 run tail residue
  have less := dropOfMargin floor (Nat.pow_pos (by decide : 0<(2:Nat)))
    (renewalBalance run tail) price
  have initial :=  A2HalfAdaptive.ones_segment x h (by omega) phase.2.1 run
  have history := compose (compose origin initial) tail
  simp only [Nat.pow_one,Nat.mul_one] at history
  exact ⟨history,less,exactPhase,finish phaseY less history (by omega)⟩

/-- The real word (1,3,1) has a contracting book and gives the same
    ternary phase, even when the incoming cut has a different residue. -/
theorem afterOneThreeOne {N x Y j S B : Nat} (floor : 7≤x)
    (origin : Segment N x j S B) (tail : Segment x Y 3 5 31) :
    Segment N Y (j+3) (S+5) (27*B+2^S*31) ∧ Y<x ∧ Y%27=17 ∧
      (Descended N ∨ (OnesPhase N Y ∧ Y-N<x-N)) := by
  have book : 32*Y=27*x+31 := tail.book
  have less : Y<x := by omega
  have phase : Y%27=17 := by omega
  have history := compose origin tail
  exact ⟨history,less,phase,finish (by omega) less history (by omega)⟩

/-- A fixed seed cannot support an infinite mixture whose actual
    successive segments satisfy one of the two contracting guards. -/
theorem noInfiniteGuardedMix {N : Nat} (cuts : Nat → Nat)
    (phase : ∀ i, OnesPhase N (cuts i))
    (history : ∀ i, ∃ j S B, Segment N (cuts i) j S B)
    (real : ∀ i, (∃ h a, 32≤cuts i ∧ Ones (cuts i) h ∧
      Segment (orbit (cuts i) h) (cuts (i+1)) 1 a 1 ∧
      (a%18=7 ∨ a%18=13) ∧ 32*3^(h+1)≤31*2^(h+a)) ∨
      (7≤cuts i ∧ Segment (cuts i) (cuts (i+1)) 3 5 31)) : False := by
  have stepDrop (i : Nat) : cuts (i+1)<cuts i := by
    obtain ⟨j,S,B,origin⟩ := history i
    rcases real i with ⟨h,a,floor,run,tail,exponent,price⟩ | ⟨floor,tail⟩
    · exact (afterOnesRenewal floor (phase i) origin run tail exponent price).2.1
    · exact (afterOneThreeOne floor origin tail).2.1
  have budget (i : Nat) : cuts i+i≤cuts 0 := by
    induction i with
    | zero => simp
    | succ i prior =>
      have decrease := stepDrop i
      omega
  have impossible := budget (cuts 0+1)
  omega

end CollatzCharacterBridge.Front4bW46W3TailOnes

#print axioms CollatzCharacterBridge.Front4bW46W3TailOnes.renewalPhase
#print axioms CollatzCharacterBridge.Front4bW46W3TailOnes.renewalBalance
#print axioms CollatzCharacterBridge.Front4bW46W3TailOnes.afterOnesRenewal
#print axioms CollatzCharacterBridge.Front4bW46W3TailOnes.afterOneThreeOne
#print axioms CollatzCharacterBridge.Front4bW46W3TailOnes.noInfiniteGuardedMix
