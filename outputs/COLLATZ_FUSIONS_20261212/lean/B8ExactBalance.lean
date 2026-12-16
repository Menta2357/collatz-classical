import Q81B8StrictStitch

namespace CollatzCharacterBridge.B8ExactBalance

open A2Header (Physical physical_endpoint)
open StagedCylinder (Segment compose)
open Front4bB8Debt (Admitted)
open A2CertifiedLanding (Descended Landing)
open A2LongDoseStrictReentry (localCost)

set_option maxHeartbeats 600000
set_option maxRecDepth 12000

/-- The debt in coordinates shifted by one, with denominator 2^S. -/
def charge (k S C : Nat) : Nat := C+2^S-3^k

private theorem shiftedExists {Y Q k S : Nat} (path : Physical Y k S Q) :
    ∃ D, 2^S*(Q+1)=3^k*(Y+1)+D := by
  induction path with
  | refl _ => exact ⟨0,by simp⟩
  | @edge Y a Q _ _ _ _ positive book =>
    have pow : 2≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) positive
    exact ⟨2^a-2,by simp only [Nat.pow_one,Nat.mul_add,Nat.mul_one]; omega⟩
  | append _ _ ihL ihR =>
    obtain ⟨D,eD⟩ := ihL
    obtain ⟨E,eE⟩ := ihR
    exact ⟨_,(FixedSourceRun.history_transport eD eE).trans (Nat.add_assoc _ _ _)⟩

theorem exactCharge {Y Q k S C : Nat} (tail : Segment Y Q k S C) :
    3^k≤C+2^S ∧ 2^S*(Q+1)=3^k*(Y+1)+charge k S C := by
  obtain ⟨D,shifted⟩ := shiftedExists tail.physical
  have book := tail.book
  simp only [charge,Nat.mul_add,Nat.mul_one] at shifted ⊢
  omega

/-- A new episode charges the old defect at its own rate before
adding its local debt. Both clocks are composed by the physical book. -/
theorem chargeCompose {Y X Q k S C l R E : Nat} (pre : Segment Y X k S C)
    (tail : Segment X Q l R E) :
    charge (k+l) (S+R) (3^l*C+2^S*E) = 3^l*charge k S C+2^S*charge l R E := by
  have exactWhole := (exactCharge (compose pre tail)).2
  have viaShift := (FixedSourceRun.history_transport (exactCharge pre).2 (exactCharge tail).2).trans
    (Nat.add_assoc _ _ _)
  omega

/-- For 1^r 2^q 1, the scaled debt is 6·2^r·(4^q−3^q).
Dividing by 2^(r+2q+1) gives Nexo's 3·(1−(3/4)^q). -/
theorem episodeCharge (r q : Nat) :
    charge (r+q+1) (r+2*q+1) (3*localCost r q+2^(r+2*q))
      = 6*(2^r*(4^q-3^q)) := by
  have rle := Nat.pow_le_pow_left (by decide : (2:Nat)≤3) r
  have qle := Nat.pow_le_pow_left (by decide : (3:Nat)≤4) q
  have splitR : 3^q*(3^r-2^r)+3^q*2^r = 3^(r+q) := by
    rw [←Nat.mul_add,Nat.sub_add_cancel rle,Nat.pow_add,Nat.mul_comm (3^q)]
  have splitQ : 2^r*(4^q-3^q)+3^q*2^r = 2^(r+2*q) := by
    rw [Nat.mul_comm (3^q),←Nat.mul_add,Nat.sub_add_cancel qle,Nat.pow_add,Nat.pow_mul]
  simp only [charge,localCost,Nat.pow_succ _ (_+_),Nat.mul_comm _ 2,Nat.mul_comm _ 3]
  omega

/-- Exact, cleared-denominator comparison against the CURRENT pivot. -/
def covers (Y k S C : Nat) : Prop := 3^k*Y+C<2^S*Y

theorem covers_iff {Y Q k S C : Nat} (tail : Segment Y Q k S C) :
    covers Y k S C ↔ Q<Y := by
  rw [covers,←tail.book]
  exact ⟨Nat.lt_of_mul_lt_mul_left,
    fun h => Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide : 0<(2:Nat)))⟩

/-- The same balance expressed as savings versus exact accumulated debt.
No record condition on intermediate products is needed. -/
theorem covers_iff_charge {Y Q k S C : Nat} (tail : Segment Y Q k S C) :
    covers Y k S C ↔
      3^k*(Y+1)+charge k S C < 2^S*(Y+1) := by
  rw [←(exactCharge tail).2,covers_iff tail]
  constructor
  · intro h
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
  · intro h
    have := Nat.lt_of_mul_lt_mul_left h
    omega

/-- A bound under the original seed uses the same book, with N on the right. -/
theorem below_seed_iff {N Y Q k S C : Nat} (tail : Segment Y Q k S C) :
    3^k*Y+C<2^S*N ↔ Q<N := by
  rw [←tail.book]
  exact ⟨Nat.lt_of_mul_lt_mul_left,
    fun h => Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide : 0<(2:Nat)))⟩

/-- A real last two certifies the cut phase for the following one. -/
theorem phase_after_two {P K : Nat} (dose : Segment P K 1 2 1) : K%3=1 := by
  have book : 4*K=3*P+1 := dose.book
  omega

private theorem finalBits {K Q a : Nat} (exit : Segment K Q 1 a 1) :
    0<Q ∧ Q%2=1 := by
  rw [←physical_endpoint exit.physical]
  exact ⟨step_pos _,step_odd _⟩

private theorem withExit {Y K Q k S C a : Nat} (pre : Segment Y K k S C)
    (exit : Segment K Q 1 a 1) :
    Segment Y Q (k+1) (S+a) (3*C+2^S) := by
  simpa only [Nat.pow_one,Nat.mul_one] using compose pre exit

/-- The complete connector can repay an expansion and return to B8.
The only phase needed is the one immediately before the final one. -/
theorem return_one {N Y K Q j R B k S C : Nat}
    (admit : Admitted N Y) (origin : Segment N Y j R B)
    (pre : Segment Y K k S C) (phase : K%3=1) (exit : Segment K Q 1 1 1)
    (margin : covers Y (k+1) (S+1) (3*C+2^S)) :
    Segment Y Q (k+1) (S+1) (3*C+2^S) ∧
    Segment N Q (j+(k+1)) (R+(S+1)) (3^(k+1)*B+2^R*(3*C+2^S)) ∧
    Q<Y ∧ (Descended N ∨ (Admitted N Q ∧ Q-N<Y-N)) := by
  have tail := withExit pre exit
  have below := (covers_iff tail).mp margin
  have whole := compose origin tail
  have bits := finalBits exit
  have width := admit.2.1
  refine ⟨tail,whole,below,?_⟩
  by_cases low : Q<N
  · exact Or.inl ⟨Q,_,_,_,bits.1,bits.2,low,whole⟩
  · have book : 2*Q=3*K+1 := exit.book
    exact Or.inr ⟨⟨by omega,by omega,bits.2,by omega⟩,
      Nat.sub_lt_sub_right (by omega) below⟩

/-- This is a numerical test at exponent one for the same final
numerator. The last valuation in the physical book stays at a. -/
theorem strong_exit {N Y K Q j R B k S C a : Nat}
    (big : 1<N) (admit : Admitted N Y) (origin : Segment N Y j R B)
    (pre : Segment Y K k S C) (exit : Segment K Q 1 a 1) (strong : 3≤a)
    (margin : covers Y (k+1) (S+1) (3*C+2^S)) :
    Segment Y Q (k+1) (S+a) (3*C+2^S) ∧
    Segment N Q (j+(k+1)) (R+(S+a)) (3^(k+1)*B+2^R*(3*C+2^S)) ∧
    Q<Y ∧ Q<2*N ∧ Landing N Q ∧ (4≤a → Descended N) := by
  have tail := withExit pre exit
  have whole := compose origin tail
  have bits := finalBits exit
  have limit : 2^a*Q<2*Y := by
    have bound : 3*K+1<2*Y :=
      (Nat.lt_of_mul_lt_mul_left (show 2^S*(3*K+1)<2^S*(2*Y) by
        have h : 3^(k+1)*Y+(3*C+2^S)<2^(S+1)*Y := margin
        rw [Nat.pow_succ 3 k,Nat.pow_succ 2 S] at h
        have eq : 2^S*(3*K+1)=3^k*3*Y+(3*C+2^S) := by
          calc
            _ = 3*(2^S*K)+2^S := by rw [Nat.mul_add,Nat.mul_one]; ac_rfl
            _ = _ := by rw [pre.book,Nat.mul_add]; ac_rfl
        rw [eq,←Nat.mul_assoc]
        exact h))
    have edge : 2^a*Q=3*K+1 := exit.book
    rwa [edge]
  have wide := admit.2.1
  have minPow : 8≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) strong
  have low := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right Q minPow) limit
  have inside : Q<2*N := by omega
  refine ⟨tail,whole,by omega,inside,
    A2CertifiedLanding.reduce_window_certified big whole bits.1 bits.2 (by omega),?_⟩
  intro bigger
  have power : 16≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) bigger
  have lower := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right Q power) limit
  exact ⟨Q,_,_,_,bits.1,bits.2,by omega,whole⟩

end CollatzCharacterBridge.B8ExactBalance
