import Q81PureHighThree
import Q81PaidThirdStart

namespace CollatzCharacterBridge.Q81RechargeBalance

open StagedCylinder (Segment compose)
open Q81PureHighThree (Band Hop hop_book)
open A2SecondSwitchWordCompiler (ValWord compile_word)

set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

/-- A rank drop at the preceding checkpoint, with a physical endpoint
and the entire book from the same N. -/
def Repaid (N P Q j S B : Nat) : Prop :=
  ∃ k R C, 0<k ∧ Segment P Q k R C ∧
    Segment N Q (j+k) (S+R) (3^k*B+2^S*C) ∧ Q<P ∧
    (A2CertifiedLanding.Descended N ∨ (Q-N<P-N ∧ (6*N≤Q → Band N Q)))

private theorem settled {N P Q j S B k R C : Nat} (high : Band N P)
    (origin : Segment N P j S B) (tail : Segment P Q k R C)
    (live : 0<k) (below : Q<P) : Repaid N P Q j S B := by
  have full := compose origin tail
  have cap := high.2
  refine ⟨k,R,C,live,tail,full,below,?_⟩
  by_cases z : Q<N
  · have np : 0<N := by omega
    have ep := A2Header.physical_endpoint full.physical
    have qo : Q%2=1 := by
      rw [←ep,show j+k=j+k-1+1 by omega]
      exact step_odd _
    exact Or.inl ⟨Q,_,_,_,ep ▸ orbit_pos N np _,qo,z,full⟩
  · exact Or.inr ⟨Nat.sub_lt_sub_right (by omega) below,fun h => ⟨h,by omega⟩⟩

private theorem hop_bound {N P Z : Nat} (hop : Hop N P Z) :
    64*(Z+1)≤81*(P+3) := by
  rcases hop_book hop with short|long
  · have book : 32*Z=27*P+49 := short.book
    omega
  · have book : 64*Z=81*P+179 := long.book
    omega

private theorem weak_bound {Z r s : Nat} (positive : 0<Z) (odd : Z%2=1)
    (ones : FixedSourceRun.Ones Z r)
    (twos : TwosCompression.Twos (orbit Z r) s) :
    (2^r*4^s)*(orbit Z (r+s)-1)≤3^(r+s)*(Z+1) := by
  let V := orbit Z r
  let Q := orbit V s
  have vBook : 2^r*V=3^r*Z+(3^r-2^r) :=
    (A2HalfAdaptive.ones_segment Z r positive odd ones).book
  have rLe : 2^r≤3^r := Nat.pow_le_pow_left (by decide) r
  have sv : 2^r*(V+1)=3^r*(Z+1) := by
    simp only [Nat.mul_add,Nat.mul_one]
    rw [vBook,Nat.add_assoc,Nat.sub_add_cancel rLe]
  have pow : (2:Nat)^(2*s)=4^s := Nat.pow_mul 2 2 s
  have qBook : 4^s*Q=3^s*V+(4^s-3^s) := by
    simpa only [pow] using A2LongDosePhysicalWordBridge.twos_ledger_of_word twos
  have sq : 4^s*(Q-1)≤3^s*(V+1) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one,qBook,Nat.mul_add,Nat.mul_one]
    have gap : 4^s-3^s≤4^s := Nat.sub_le _ _
    omega
  rw [orbit_add]
  change (2^r*4^s)*(Q-1)≤3^(r+s)*(Z+1)
  calc
    _ = 2^r*(4^s*(Q-1)) := by ac_rfl
    _ ≤ 2^r*(3^s*(V+1)) := Nat.mul_le_mul_left _ sq
    _ = 3^s*(2^r*(V+1)) := by ac_rfl
    _ = _ := by rw [sv,Nat.pow_add]; ac_rfl

/-- Sufficient payment at the *earlier* checkpoint after a pure hop.
All intermediate cuts can lie above that checkpoint, even above 9N.
The inequality depends on the physical counts of ones and twos. -/
theorem arbitrary_ones_then_twos {N P Z j S B r s : Nat}
    (big : 32≤N) (origin : Segment N P j S B) (hop : Hop N P Z)
    (ones : FixedSourceRun.Ones Z r) (twos : TwosCompression.Twos (orbit Z r) s)
    (slope : 4*3^(r+s)≤3*(2^r*4^s)) :
    Repaid N P (orbit Z (r+s)) j S B := by
  let D := 2^r*4^s
  let A := 3^(r+s)
  let Q := orbit Z (r+s)
  have dp : 0<D := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have zPos : 0<Z := by have := hop.2.1.1; omega
  have zOdd : Z%2=1 := by
    rcases hop_book hop with h|h
    · rw [←A2Header.physical_endpoint h.physical]
      exact orbit_odd _ (by have b := h.book; omega) _
    · rw [←A2Header.physical_endpoint h.physical]
      exact orbit_odd _ (by have b := h.book; omega) _
  have weak : D*(Q-1)≤A*(Z+1) := weak_bound zPos zOdd ones twos
  have gain : 64*(D*(Q-1))≤81*A*(P+3) := calc
    _ ≤ 64*(A*(Z+1)) := Nat.mul_le_mul_left 64 weak
    _ = A*(64*(Z+1)) := by ac_rfl
    _ ≤ A*(81*(P+3)) := Nat.mul_le_mul_left A (hop_bound hop)
    _ = _ := by ac_rfl
  change 4*A≤3*D at slope
  have scaled : 256*(D*(Q-1))≤243*D*(P+3) := calc
    _ = 4*(64*(D*(Q-1))) := by simp only [←Nat.mul_assoc,Nat.reduceMul]
    _ ≤ 4*(81*A*(P+3)) := Nat.mul_le_mul_left 4 gain
    _ = 81*((4*A)*(P+3)) := by ac_rfl
    _ ≤ 81*((3*D)*(P+3)) :=
      Nat.mul_le_mul_left 81 (Nat.mul_le_mul_right (P+3) slope)
    _ = _ := by simp only [←Nat.mul_assoc,Nat.reduceMul]
  have linear : 243*(P+3)<256*(P-1) := by have := hop.1.1; omega
  have strict : 256*(D*(Q-1))<256*(D*(P-1)) := calc
    _ ≤ 243*D*(P+3) := scaled
    _ = D*(243*(P+3)) := by ac_rfl
    _ < D*(256*(P-1)) := Nat.mul_lt_mul_of_pos_left linear dp
    _ = _ := by ac_rfl
  have reduced := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left strict)
  have below : Q<P := by omega
  have tail := A2LongDosePhysicalWordBridge.one_two_tail zPos zOdd ones twos
  rcases hop_book hop with h|h
  · exact settled hop.1 origin (compose h tail) (by omega) below
  · exact settled hop.1 origin (compose h tail) (by omega) below

/-- A simple schedule implying the preceding exact slope condition. -/
theorem schedule {r s : Nat} (more : 2*r+1≤s) :
    4*3^(r+s)≤3*(2^r*4^s) := by
  let t := s-(2*r+1)
  have eq : s=2*r+1+t := by dsimp only [t]; omega
  rw [eq,show r+(2*r+1+t)=3*r+1+t by omega]
  simp only [Nat.pow_add,Nat.pow_mul,Nat.pow_one,Nat.reducePow]
  have a : 27^r≤32^r := Nat.pow_le_pow_left (by decide) r
  have b : 3^t≤4^t := Nat.pow_le_pow_left (by decide) t
  have split : (32:Nat)^r=2^r*16^r := by rw [←Nat.mul_pow]
  calc
    _ = 3*4*(27^r*3^t) := by ac_rfl
    _ ≤ 3*4*(32^r*4^t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul a b)
    _ = _ := by rw [split]; ac_rfl

/-- The smallest compensated high excursion after the short pure hop. -/
theorem short_then_one_two {N P Z H Q j S B : Nat} (big : 32≤N)
    (origin : Segment N P j S B) (high : Band N P)
    (pure : Segment P Z 3 5 49) (one : Segment Z H 1 1 1)
    (two : Segment H Q 1 2 1) :
    Segment P Q 5 8 601 ∧
    Segment N Q (j+5) (S+8) (243*B+2^S*601) ∧ Repaid N P Q j S B := by
  have all : Segment P Q 5 8 601 := compose (compose pure one) two
  have law : 256*Q=243*P+601 := all.book
  have floor : 6*32≤P := Nat.le_trans (Nat.mul_le_mul_left 6 big) high.1
  have enough : 601<13*P :=
    Nat.lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left 13 floor)
  have covers : 256*Q<256*P := calc
    _ = 243*P+601 := law
    _ < 243*P+13*P := Nat.add_lt_add_left enough _
    _ = _ := by omega
  exact ⟨all,compose origin all,settled high origin all (by decide)
    (Nat.lt_of_mul_lt_mul_left covers)⟩

end CollatzCharacterBridge.Q81RechargeBalance
