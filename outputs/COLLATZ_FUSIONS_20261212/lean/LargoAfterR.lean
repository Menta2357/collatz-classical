import M2Band

namespace CollatzCharacterBridge.Q81LongAfterR

open StagedCylinder (Segment compose)

set_option maxHeartbeats 2800000

/-- Positive additive of the whole conditional word from Q through the
post-R exit. -/
def cost (r : Nat) : Nat := 4041*3^(r+2)+2^(r+12)

/-- At r=5 the slope margin is 2428309*N against the additive 8968739.
Each further one multiplies the principal load by three, the small load
by two, and the available denominator by four. -/
theorem margin (N r : Nat) (large : 32≤N) (long : 5≤r) :
    3^(r+2)*(6561*N+4041)+2^(r+12)<2^(2*r+14)*N := by
  have aux (k : Nat) :
      3^(5+k+2)*(6561*N+4041)+2^(5+k+12)<2^(2*(5+k)+14)*N := by
    induction k with
    | zero =>
      simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMul,Nat.reducePow]
      omega
    | succ k ih =>
      have lift {A B C : Nat} (h : A+B<C) : 3*A+2*B<4*C := by omega
      have pow3 : 3^((5+k)+1+2)=3*3^((5+k)+2) := by
        rw [show (5+k)+1+2=((5+k)+2)+1 by omega, Nat.pow_succ]
        ac_rfl
      have pow2 : 2^((5+k)+1+12)=2*2^((5+k)+12) := by
        rw [show (5+k)+1+12=((5+k)+12)+1 by omega, Nat.pow_succ]
        ac_rfl
      have pow4 : 2^(2*((5+k)+1)+14)=4*2^(2*(5+k)+14) := by
        rw [show 2*((5+k)+1)+14=(2*(5+k)+14)+2 by omega, Nat.pow_add]
        simp only [Nat.reducePow]
        ac_rfl
      rw [show 5+(k+1)=(5+k)+1 by omega]
      calc
        3^((5+k)+1+2)*(6561*N+4041)+2^((5+k)+1+12)
            = 3*(3^((5+k)+2)*(6561*N+4041))+2*2^((5+k)+12) := by
                rw [pow3,pow2]
                ac_rfl
        _ < 4*(2^(2*(5+k)+14)*N) := lift ih
        _ = 2^(2*((5+k)+1)+14)*N := by rw [pow4]; ac_rfl
  let k := r-5
  have shape : r=5+k := by dsimp [k]; omega
  rw [shape]
  exact aux k

private theorem margin_cost (N r : Nat) (large : 32≤N) (long : 5≤r) :
    9*3^(r+8)*N+cost r<2^(2*r+14)*N := by
  have h := margin N r large long
  have same : 9*3^(r+8)*N+cost r =
      3^(r+2)*(6561*N+4041)+2^(r+12) := by
    unfold cost
    rw [show r+8=(r+2)+6 by omega, Nat.pow_add]
    simp only [Nat.reducePow]
    calc
      9*(3^(r+2)*729)*N+(4041*3^(r+2)+2^(r+12))
          = 3^(r+2)*(9*729*N+4041)+2^(r+12) := by
              rw [Nat.mul_add]
              ac_rfl
      _ = _ := by rw [show (9:Nat)*729=6561 by decide]
  rw [same]
  exact h

private theorem cost_parts (r : Nat) :
    3*(3^(r+1)*1993+2^11*(3^(r+1)-2^(r+1)))+2^(r+14)=cost r := by
  have order : 2^(r+1)≤3^(r+1) := Nat.pow_le_pow_left (by decide) _
  have p2 : 2^(r+12)=2048*2^(r+1) := by
    rw [show r+12=(r+1)+11 by omega,Nat.pow_add]
    simp only [Nat.reducePow]
    ac_rfl
  have p4 : 2^(r+14)=4*2^(r+12) := by
    rw [show r+14=(r+12)+2 by omega,Nat.pow_add]
    simp only [Nat.reducePow]
    ac_rfl
  have p3 : 3^(r+2)=3*3^(r+1) := by
    rw [show r+2=(r+1)+1 by omega,Nat.pow_succ]
    ac_rfl
  unfold cost
  rw [p4,p2,p3]
  simp only [Nat.reducePow]
  omega

/-- Compose the already-certified physical prefix, the actual long bank
and the first physical edge after R, without changing its additive. -/
theorem word_of_parts {Q X R Z r a : Nat}
    (head : Segment Q X 6 11 1993)
    (bank : Segment X R (r+1) (r+3) (3^(r+1)-2^(r+1)))
    (last : Segment R Z 1 a 1) :
    Segment Q Z (r+8) (r+14+a) (cost r) := by
  have first : Segment Q R (r+7) (r+14)
      (3^(r+1)*1993+2^11*(3^(r+1)-2^(r+1))) := by
    simpa only [show 6+(r+1)=r+7 by omega,
      show 11+(r+3)=r+14 by omega] using (compose head bank)
  have whole := compose first last
  simpa only [show r+7+1=r+8 by omega, Nat.pow_one, Nat.mul_one,
    cost_parts r] using whole

/-- The bank premise above is produced by genuine valuation-one steps
followed by a genuine valuation-three rupture. -/
theorem bank_of_ones {X R r : Nat} (positive : 0<X) (odd : X%2=1)
    (ones : FixedSourceRun.Ones X r)
    (breaking : Segment (orbit X r) R 1 3 1) :
    Segment X R (r+1) (r+3) (3^(r+1)-2^(r+1)) := by
  have run := A2HalfAdaptive.ones_segment X r positive odd ones
  have raw := compose run breaking
  have order : 2^r≤3^r := Nat.pow_le_pow_left (by decide) _
  have costBank : 3*(3^r-2^r)+2^r=3^(r+1)-2^(r+1) := by
    rw [Nat.pow_succ,Nat.pow_succ]
    omega
  simpa only [Nat.pow_one,Nat.mul_one,costBank] using raw

/-- The source N and the physical word from Q to Z keep independent
clocks and the exact additive; the numerical guard closes below N. -/
theorem descend_after_R {N Q Z j S B r a : Nat} (large : 32≤N)
    (height : Q<9*N) (origin : Segment N Q j S B)
    (word : Segment Q Z (r+8) (r+14+a) (cost r))
    (long : 5≤r) (strong : r≤a) :
    Segment N Z (j+(r+8)) (S+(r+14+a))
      (3^(r+8)*B+2^S*cost r) ∧ Z<N := by
  have full := compose origin word
  have term : 3^(r+8)*Q≤9*3^(r+8)*N := by
    calc
      _ ≤ 3^(r+8)*(9*N) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl
  have price : 3^(r+8)*Q+cost r<2^(2*r+14)*N := by
    have m := margin_cost N r large long
    omega
  have powers : 2^(2*r+14)≤2^(r+14+a) :=
    Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega)
  have finalPrice : 2^(r+14+a)*Z<2^(r+14+a)*N := by
    rw [word.book]
    have raised := Nat.mul_le_mul_right N powers
    omega
  exact ⟨full,Nat.lt_of_mul_lt_mul_left finalPrice⟩

/-- A physical last edge supplies the positive odd terminal needed by
ordinary strong induction below the unchanged N. -/
theorem descend_from_parts {N Q X R Z j S B r a : Nat} (large : 32≤N)
    (height : Q<9*N) (origin : Segment N Q j S B)
    (head : Segment Q X 6 11 1993)
    (bank : Segment X R (r+1) (r+3) (3^(r+1)-2^(r+1)))
    (last : Segment R Z 1 a 1) (long : 5≤r) (strong : r≤a) :
    Segment N Z (j+(r+8)) (S+(r+14+a))
      (3^(r+8)*B+2^S*cost r) ∧ 0<Z ∧ Z%2=1 ∧ Z<N := by
  have word := word_of_parts head bank last
  obtain ⟨full,below⟩ := descend_after_R large height origin word long strong
  have positive : 0<Z := by
    rw [←A2Header.physical_endpoint last.physical]
    exact step_pos _
  have odd : Z%2=1 := by
    rw [←A2Header.physical_endpoint last.physical]
    exact step_odd _
  exact ⟨full,positive,odd,below⟩

/-- Complete conditional physical connector: prefixed six-return word,
real ones, real three, and a final real exit of valuation at least r. -/
theorem descend_from_run {N Q X R Z j S B r a : Nat} (large : 32≤N)
    (height : Q<9*N) (origin : Segment N Q j S B)
    (head : Segment Q X 6 11 1993)
    (ones : FixedSourceRun.Ones X r)
    (breaking : Segment (orbit X r) R 1 3 1)
    (last : Segment R Z 1 a 1) (long : 5≤r) (strong : r≤a) :
    Segment N Z (j+(r+8)) (S+(r+14+a))
      (3^(r+8)*B+2^S*cost r) ∧ 0<Z ∧ Z%2=1 ∧ Z<N := by
  have positive : 0<X := by
    rw [←A2Header.physical_endpoint head.physical]
    exact step_pos _
  have odd : X%2=1 := by
    rw [←A2Header.physical_endpoint head.physical]
    exact step_odd _
  have bank := bank_of_ones positive odd ones breaking
  exact descend_from_parts large height origin head bank last long strong

end CollatzCharacterBridge.Q81LongAfterR
