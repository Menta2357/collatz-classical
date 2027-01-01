import R370RegionClockBudget
namespace R370ParityMoment
open TerrasClock (orbit shortcut oddCount oddCount_add)
open scoped BigOperators
set_option maxHeartbeats 1500000

def weight (x : Nat) : Nat → Nat
  | 0 => 1
  | h+1 => (if x%2=1 then 26 else 15)*weight (shortcut x) h

theorem square_lower (x h : Nat) :
    225^h*3^oddCount x h ≤ (weight x h)^2 := by
  induction h generalizing x with
  | zero => simp [weight,oddCount]
  | succ h ih =>
    have ho : oddCount x (h+1)=(if x%2=1 then 1 else 0)+oddCount (shortcut x) h := by
      rw [show h+1=1+h by omega,oddCount_add]
      simp [oddCount,orbit]
    rw [ho]
    by_cases hz : x%2=1
    · simp only [weight,hz,if_pos,pow_succ,pow_add,mul_pow]
      norm_num
      have hh := Nat.mul_le_mul_left 675 (ih (shortcut x))
      have hm : 675*(weight (shortcut x) h)^2≤676*(weight (shortcut x) h)^2 :=
        Nat.mul_le_mul_right _ (by decide)
      nlinarith only [hh,hm]
    · simp only [weight,hz,if_neg,Nat.zero_add,pow_succ,mul_pow]
      norm_num
      nlinarith only [Nat.mul_le_mul_left 225 (ih (shortcut x))]

theorem sum_pairs (f : Nat→Nat) (n : Nat) :
    (∑ i ∈ Finset.range (2*n),f i)=∑ i ∈ Finset.range n,(f (2*i)+f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,ih]
    omega

def mult (x : Nat) := if x%2=1 then 3 else 1
def coeff (x : Nat) := if x%2=1 then 26 else 15

theorem shortcut_lift (a d : Nat) :
    shortcut (a+2*d)=shortcut a+mult a*d := by
  unfold shortcut mult
  have he : (a+2*d)%2=1 ↔ a%2=1 := by omega
  by_cases ha : a%2=1
  · simp [ha,he.mpr ha]; omega
  · have hb : ¬(a+2*d)%2=1 := fun h=>ha (he.mp h)
    simp [ha,hb]; omega

theorem weight_lift (a b v h : Nat) :
    weight (a+2*(b*v)) (h+1)=coeff a*weight (shortcut a+(mult a*b)*v) h := by
  have he : (a+2*(b*v))%2=1 ↔ a%2=1 := by omega
  change (if (a+2*(b*v))%2=1 then 26 else 15)*weight (shortcut (a+2*(b*v))) h = _
  rw [shortcut_lift,Nat.mul_assoc]
  unfold coeff
  by_cases ha : a%2=1
  · simp [ha,he.mpr ha]
  · have hb : ¬(a+2*(b*v))%2=1 := fun h=>ha (he.mp h)
    simp [ha,hb]

theorem odd_mult (a b : Nat) (hb : b%2=1) : (mult a*b)%2=1 := by
  unfold mult
  split <;> omega

theorem sum_mul_const (c n : Nat) (f : Nat→Nat) :
    (∑ i ∈ Finset.range n,c*f i)=c*(∑ i ∈ Finset.range n,f i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,Nat.mul_add]

theorem moment (h a b : Nat) (hb : b%2=1) :
    (∑ v ∈ Finset.range (2^h),weight (a+b*v) h)=41^h := by
  induction h generalizing a b with
  | zero => simp [weight]
  | succ h ih =>
    rw [pow_succ,Nat.mul_comm (2^h) 2,sum_pairs]
    have even (v : Nat) : weight (a+b*(2*v)) (h+1) =
        coeff a*weight (shortcut a+(mult a*b)*v) h := by
      rw [show a+b*(2*v)=a+2*(b*v) by ring]
      exact weight_lift a b v h
    have odd (v : Nat) : weight (a+b*(2*v+1)) (h+1) =
        coeff (a+b)*weight (shortcut (a+b)+(mult (a+b)*b)*v) h := by
      rw [show a+b*(2*v+1)=a+b+2*(b*v) by ring]
      exact weight_lift (a+b) b v h
    simp_rw [even,odd]
    rw [Finset.sum_add_distrib,sum_mul_const,sum_mul_const,
      ih _ _ (odd_mult a b hb),ih _ _ (odd_mult (a+b) b hb),pow_succ]
    have hflip : (a+b)%2=1 ↔ ¬a%2=1 := by omega
    unfold coeff
    by_cases ha : a%2=1
    · have hnot : ¬(a+b)%2=1 := fun h=>(hflip.mp h) ha
      simp [ha,hnot]; ring
    · simp [ha,hflip.mpr ha]; ring

end R370ParityMoment
