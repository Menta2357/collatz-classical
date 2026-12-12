import Q81RechargeActivation
import Q81RechargeHighOne

namespace CollatzCharacterBridge.Q81GrowingOneDecision

open StagedCylinder (Segment compose)
open FixedSourceRun (Ones)
open TwosCompression (Twos)
open Q81PureHighThree (Band Hop)
open Q81RechargeDoseClosure (Settled)

set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

def bankCost (r d : Nat) : Nat := A2LongDoseStrictReentry.localCost r d

/-- Exact multiplier bound for a complete ones-and-twos bank. -/
def Budget (r d : Nat) : Prop := 16*3^(r+d)≤9*(2^r*4^d)

theorem budget_of_doses {r d : Nat} (enough : 2*r+2≤d) : Budget r d := by
  let t := d-(2*r+2)
  have shape : d=2*r+2+t := by dsimp only [t]; omega
  unfold Budget
  rw [shape,show r+(2*r+2+t)=3*r+2+t by omega]
  simp only [Nat.pow_add,Nat.pow_mul,Nat.reducePow]
  have rLe : 27^r≤32^r := Nat.pow_le_pow_left (by decide) r
  have tLe : 3^t≤4^t := Nat.pow_le_pow_left (by decide) t
  have combine : (32:Nat)^r=2^r*16^r := by rw [←Nat.mul_pow]
  calc
    _ = 144*(27^r*3^t) := by
      rw [show (144:Nat)=16*9 by decide]
      ac_rfl
    _ ≤ 144*(32^r*4^t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul rLe tLe)
    _ = _ := by rw [combine,show (144:Nat)=9*16 by decide]; ac_rfl

/-- Price the physical bank in shifted height, then clear the exact
denominator. The total additive allowance is included in the bound. -/
theorem budget_height {H r d : Nat} (hp : 0<H) (ho : H%2=1)
    (ones : Ones H r) (twos : Twos (orbit H r) d) (budget : Budget r d) :
    16*orbit H (r+d)≤9*H+25 := by
  let A := orbit H r
  let K := orbit A d
  let D := 2^r*4^d
  let G := 3^(r+d)
  have aEq : 2^r*A=3^r*H+(3^r-2^r) := (A2HalfAdaptive.ones_segment H r hp ho ones).book
  have order : 2^r≤3^r := Nat.pow_le_pow_left (by decide) r
  have aShift : 2^r*(A+1)=3^r*(H+1) := by
    simp only [Nat.mul_add,Nat.mul_one]
    rw [aEq,Nat.add_assoc,Nat.sub_add_cancel order]
  have f : (2:Nat)^(2*d)=4^d := Nat.pow_mul 2 2 d
  have kEq : 4^d*K=3^d*A+(4^d-3^d) := by
    simpa only [f] using A2LongDosePhysicalWordBridge.twos_ledger_of_word twos
  have kUpper : 4^d*K≤3^d*(A+1)+4^d := by
    rw [kEq,Nat.mul_add,Nat.mul_one]
    have gap : 4^d-3^d≤4^d := Nat.sub_le _ _
    omega
  have gain : D*K≤G*(H+1)+D := calc
    _ = 2^r*(4^d*K) := by dsimp only [D]; ac_rfl
    _ ≤ 2^r*(3^d*(A+1)+4^d) := Nat.mul_le_mul_left _ kUpper
    _ = 3^d*(2^r*(A+1))+D := by dsimp only [D]; rw [Nat.mul_add]; ac_rfl
    _ = _ := by dsimp only [G]; rw [aShift,Nat.pow_add]; ac_rfl
  change 16*G≤9*D at budget
  have clearD : D*(16*K)≤D*(9*H+25) := calc
    _ = 16*(D*K) := by ac_rfl
    _ ≤ 16*(G*(H+1)+D) := Nat.mul_le_mul_left _ gain
    _ = (16*G)*(H+1)+16*D := by rw [Nat.mul_add,Nat.mul_assoc]
    _ ≤ (9*D)*(H+1)+16*D :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ budget) _
    _ = _ := by
      simp only [Nat.mul_add,Nat.mul_one]
      rw [show 9*D*H=D*(9*H) by ac_rfl]
      omega
  have dp : 0<D := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  rw [orbit_add]
  exact Nat.le_of_mul_le_mul_left clearD dp

private theorem next_phase {H r d : Nat} (twos : Twos (orbit H r) d) (live : 1≤d) :
    orbit H (r+d)%3=1 := by
  have last := twos (d-1) (by omega)
  rw [show d-1+1=d by omega] at last
  rw [orbit_add]
  omega

private theorem settle_rank {N H Q j S B : Nat} (large : 32≤N) (high : 6*N≤H)
    (book : Segment N Q j S B) (qp : 0<Q) (qo : Q%2=1)
    (small : Q<2*N+1) : Settled N H :=
  Or.inr ⟨Q,_,_,_,book,by omega,Or.inr
    (A2CertifiedLanding.reduce_window_certified (by omega) book qp qo small)⟩

private theorem settle_b8 {N H Q j S B : Nat} (book : Segment N Q j S B)
    (qp : 0<Q) (qo : Q%2=1) (phase : Q%9=2) (width : Q<8*N)
    (rank : Q<H) : Settled N H := by
  by_cases low : Q<N
  · exact Or.inl (Or.inl ⟨Q,_,_,_,qp,qo,low,book⟩)
  · exact Or.inr ⟨Q,_,_,_,book,rank,Or.inl ⟨by omega,width,qo,phase⟩⟩

/-- Once a physical bank has the budget, all its possible physical
non-two exits settle. No bound on the peak of the preceding ones run. -/
theorem settle_budget {N H j S B r d a : Nat} (large : 32≤N)
    (high : Band N H) (ho : H%2=1) (origin : Segment N H j S B)
    (ones : Ones H r) (twos : Twos (orbit H r) d)
    (liveD : 1≤d) (budget : Budget r d) (aLive : 1≤a) (notTwo : a≠2)
    (edge : Segment (orbit H (r+d)) (step (orbit H (r+d))) 1 a 1) :
    Settled N H := by
  obtain ⟨hLo,hHi⟩ := high
  let K := orbit H (r+d)
  let Q := step K
  have tail := A2LongDosePhysicalWordBridge.one_two_tail (by omega : 0<H) ho ones twos
  have full := compose origin (compose tail edge)
  have kCap : 16*K≤9*H+25 := budget_height (by omega) ho ones twos budget
  have kSmall : 16*K<81*N+25 := by omega
  have qPos := step_pos K
  have qOdd := step_odd K
  by_cases one : a=1
  · have eq : 2*Q=3*K+1 := by simpa only [one,Nat.pow_one] using edge.book
    have phase : K%3=1 := next_phase twos liveD
    exact settle_b8 (Q:=Q) full qPos qOdd (by omega) (by omega) (by omega)
  by_cases four : 4≤a
  · have bound : 16*Q≤3*K+1 :=
      edge.book ▸ Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) four)
    exact Or.inl (Or.inl ⟨Q,_,_,_,qPos,qOdd,by omega,full⟩)
  have three : a=3 := by omega
  have eq : 8*Q=3*K+1 := by simpa only [three,Nat.reducePow] using edge.book
  exact settle_rank (Q:=Q) large hLo full qPos qOdd (by omega)

private theorem bank_nonincreasing {T d : Nat} (twos : Twos T d) :
    orbit T d≤T := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have e := twos d (by omega)
    have reduced : orbit T (d+1)≤orbit T d := by omega
    exact Nat.le_trans reduced (ih (fun i hi => twos i (by omega)))

/-- A phase-one checkpoint below both bounds can exhaust all its
doses. The subsequent physical non-two exit stays below the old pivot
or produces a payment. -/
theorem finish_phase_one_bank {N H T j S B : Nat} (large : 32≤N) (high : 6*N≤H)
    (origin : Segment N T j S B) (tp : 0<T) (to : T%2=1)
    (phase : T%3=1) (cap : 16*T<81*N+25) (rank : 3*T+1<2*H) :
    Settled N H := by
  by_cases bottom : T<N
  · exact Or.inl (Or.inl ⟨T,_,_,_,tp,to,bottom,origin⟩)
  obtain ⟨d,a,twos,live,neq,edge⟩ := Q81RunTwoFrontier.firstOther T (by omega) to
  let K := orbit T d
  let Q := step K
  have reduced : K≤T := bank_nonincreasing twos
  have kPhase : K%3=1 := by
    cases d with
    | zero => exact phase
    | succ d =>
      have e := twos d (by omega)
      change orbit T (d+1)%3=1
      omega
  have book := compose origin (A2LongDosePhysicalWordBridge.twos_segment_of_word tp to twos)
  have full := compose book edge
  have qp := step_pos K
  have qo := step_odd K
  by_cases one : a=1
  · have eq : 2*Q=3*K+1 := by simpa only [one,Nat.pow_one] using edge.book
    exact settle_b8 (Q:=Q) full qp qo (by omega) (by omega) (by omega)
  have strong : 3≤a := by omega
  by_cases cheap : K<4*N+1
  · exact Or.inl (Or.inr (Q81HighConsumers.pay_quarter book edge strong cheap))
  by_cases four : 4≤a
  · have bound : 16*Q≤3*K+1 :=
      edge.book ▸ Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) four)
    exact Or.inl (Or.inl ⟨Q,_,_,_,qp,qo,by omega,full⟩)
  have three : a=3 := by omega
  have eq : 8*Q=3*K+1 := by simpa only [three,Nat.reducePow] using edge.book
  exact settle_rank (Q:=Q) large high full qp qo (by omega)

/-- A valuation four after one or two ones, or three ones from below
8N, reaches the phase-one bounds regardless of the initial expansion. -/
theorem four_after_short_ones {N H A Q j S B r : Nat} (large : 32≤N)
    (high : Band N H) (origin : Segment N H j S B)
    (run : Segment H A r r (3^r-2^r)) (last : Segment A Q 1 4 1)
    (limited : (1≤r ∧ r≤2) ∨ (r=3 ∧ H<8*N)) : Settled N H := by
  obtain ⟨floor,ceiling⟩ := high
  have aBook := run.book
  have qBook : 16*Q=3*A+1 := last.book
  have qPos : 0<Q := A2Header.physical_endpoint last.physical ▸ step_pos A
  have qOdd : Q%2=1 := A2Header.physical_endpoint last.physical ▸ step_odd A
  have qBound : 16*Q<81*N+25 ∧ 3*Q+1<2*H := by
    rcases limited with small|⟨three,tight⟩
    · have rCases : r=1 ∨ r=2 := by omega
      rcases rCases with eq|eq <;> rw [eq] at aBook <;>
        simp only [Nat.reducePow,Nat.reduceSub,Nat.mul_one] at aBook <;> omega
    · rw [three] at aBook
      simp only [Nat.reducePow,Nat.reduceSub,Nat.mul_one] at aBook
      omega
  exact finish_phase_one_bank large floor (compose (compose origin run) last) qPos qOdd
    (by omega) qBound.1 qBound.2

/-- The residual direct break and the residual maximal dose bank have
physical endpoints and independent absolute book entries. -/
def Direct (N P H j S B : Nat) : Prop :=
  8*N+5≤P ∧ H<8*N ∧ ∃ r a, 3≤r ∧ 3≤a ∧ (r=3 → a≠4) ∧ Ones H r ∧
    2*N+1≤step (orbit H r) ∧
    Segment (orbit H r) (step (orbit H r)) 1 a 1 ∧
    Segment N (step (orbit H r)) (j+(r+1)) (S+(r+a))
      (3^(r+1)*B+2^S*(3*(3^r-2^r)+2^r))

def ShortBank (N H j S B : Nat) : Prop :=
  ∃ r d a, 1≤r ∧ 1≤d ∧ d≤2*r+1 ∧ ¬Budget r d ∧ (a=1 ∨ 3≤a) ∧
    Ones H r ∧ Twos (orbit H r) d ∧
    (2*N+1≤step (orbit H (r+d))) ∧
    (a=1 → 8*N≤step (orbit H (r+d)) ∨ H≤step (orbit H (r+d))) ∧
    (3≤a → 4*N+1≤orbit H (r+d)) ∧
    Segment (orbit H (r+d)) (step (orbit H (r+d))) 1 a 1 ∧
    Segment N (step (orbit H (r+d))) (j+((r+d)+1)) (S+((r+2*d)+a))
      (3^((r+d)+1)*B+2^S*(3*bankCost r d+2^(r+2*d)))

private theorem process_bank {N H j S B r d a : Nat} (large : 32≤N)
    (high : Band N H) (ho : H%2=1) (origin : Segment N H j S B)
    (ones : Ones H r) (twos : Twos (orbit H r) d)
    (liveR : 1≤r) (liveD : 1≤d) (aLive : 1≤a) (notTwo : a≠2)
    (edge : Segment (orbit H (r+d)) (step (orbit H (r+d))) 1 a 1) :
    Settled N H ∨ ShortBank N H j S B := by
  by_cases budget : Budget r d
  · exact Or.inl (settle_budget large high ho origin ones twos liveD budget aLive notTwo edge)
  have hlo := high.1
  let K := orbit H (r+d)
  let Q := step K
  have tail := A2LongDosePhysicalWordBridge.one_two_tail (by omega : 0<H) ho ones twos
  have toK := compose origin tail
  have total : Segment N Q (j+((r+d)+1)) (S+((r+2*d)+a))
      (3^((r+d)+1)*B+2^S*(3*bankCost r d+2^(r+2*d))) := by
    simpa only [bankCost,Nat.pow_one,Nat.mul_one] using compose origin (compose tail edge)
  have qp := step_pos K
  have qo := step_odd K
  by_cases bottom : Q<2*N+1
  · exact Or.inl (settle_rank (Q:=Q) large hlo total qp qo bottom)
  by_cases cheap : 3≤a ∧ K<4*N+1
  · exact Or.inl (Or.inl (Or.inr (Q81HighConsumers.pay_quarter toK edge cheap.1 cheap.2)))
  by_cases b8 : a=1 ∧ Q<8*N ∧ Q<H
  · have eq : 2*Q=3*K+1 := by simpa only [b8.1,Nat.pow_one] using edge.book
    have phase : K%3=1 := next_phase twos liveD
    exact Or.inl (settle_b8 (Q:=Q) total qp qo (by omega) b8.2.1 b8.2.2)
  have doses : d≤2*r+1 := by
    by_cases enough : 2*r+2≤d
    · exact False.elim (budget (budget_of_doses enough))
    · omega
  have qHigh : 2*N+1≤Q := by omega
  have oneResidual (eq : a=1) : 8*N≤Q ∨ H≤Q := by omega
  have strongResidual (strong : 3≤a) : 4*N+1≤K := by omega
  exact Or.inr ⟨r,d,a,liveR,liveD,doses,budget,by omega,ones,twos,qHigh,
    oneResidual,strongResidual,edge,total⟩

/-- Exhaust the actual ones run, and the actual doses that can interrupt
it. The remaining cases are exposed with the original absolute history. -/
theorem after_actual_one {N P H V jP SP BP j S B : Nat} (large : 32≤N)
    (before : Segment N P jP SP BP) (prev : Hop N P H)
    (origin : Segment N H j S B) (one : Segment H V 1 1 1) :
    Settled N H ∨ Direct N P H j S B ∨ ShortBank N H j S B := by
  obtain ⟨hlo,hcap⟩ := prev.2.1
  have hp : 0<H := by omega
  have ho : H%2=1 := by have x : 2*V=3*H+1 := one.book; omega
  obtain ⟨r,a,ones,strong,factor⟩ := A2HalfAdaptive.first_break H ho
  let A := orbit H r
  let Q := step A
  have aPos : 0<A := orbit_pos H hp r
  have aOdd : A%2=1 := orbit_odd H ho r
  have last : Segment A Q 1 a 1 :=
    P5R3S5.step_segment A a aPos aOdd (by omega) factor
  have active : 1≤r := by
    by_cases valid : 1≤r
    · exact valid
    have r0 : r=0 := by omega
    rw [r0] at factor
    change 3*H+1=2^a*step H at factor
    have width := Nat.mul_le_mul_right (step H)
      (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 2≤a by omega))
    have physical := A2Header.physical_endpoint one.physical
    have first : 2*V=3*H+1 := one.book
    have positive := step_pos H
    change step H=V at physical
    omega
  by_cases dose : a=2
  · rw [dose] at last
    have aBig : 1<A := by
      have aBook := (A2HalfAdaptive.ones_segment H r hp ho ones).book
      have h := orbit_pos H hp r
      by_cases good : 1<A
      · exact good
      have aa : A=1 := by omega
      change 2^r*A=3^r*H+(3^r-2^r) at aBook
      rw [aa,Nat.mul_one] at aBook
      have p := Nat.pow_le_pow_left (by decide : (2:Nat)≤3) r
      have g : 0<(3:Nat)^r := Nat.pow_pos (by decide)
      have estimate := Nat.mul_le_mul_left (3^r) (show 2≤H by omega)
      simp only [Nat.mul_comm _ 2] at estimate
      omega
    obtain ⟨d,b,twos,live,neq,edge⟩ := Q81RunTwoFrontier.firstOther A aBig aOdd
    have liveD : 1≤d := by
      by_cases good : 1≤d
      · exact good
      have d0 : d=0 := by omega
      rw [d0] at edge
      change Segment A (step A) 1 b 1 at edge
      have x : 4*Q=3*A+1 := last.book
      have y : 2^b*Q=3*A+1 := edge.book
      have pos := step_pos A
      by_cases small : b=1
      · rw [small,Nat.pow_one] at y
        omega
      have width := Nat.mul_le_mul_right Q
        (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 3≤b by omega))
      change 8*Q≤2^b*Q at width
      omega
    rw [←show orbit H (r+d)=orbit A d by rw [orbit_add]] at edge
    rcases process_bank large ⟨hlo,hcap⟩ ho origin ones twos active liveD live neq edge with done|openBank
    · exact Or.inl done
    · exact Or.inr (Or.inr openBank)
  have a3 : 3≤a := by omega
  by_cases price : P<8*N+5
  · exact Or.inl (Or.inl (Or.inr (Q81RechargeHighOne.pure_then_ones before prev price ones last a3)))
  have along := A2HalfAdaptive.ones_segment H r hp ho ones
  have total : Segment N Q (j+(r+1)) (S+(r+a))
      (3^(r+1)*B+2^S*(3*(3^r-2^r)+2^r)) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose origin (compose along last)
  by_cases small : Q<2*N+1
  · exact Or.inl (settle_rank large hlo total (step_pos A) (step_odd A) small)
  have tightH : H<8*N := by
    rcases Q81PureHighThree.hop_book prev with h|h
    · have eq : 32*H=27*P+49 := h.book
      have pCap := prev.1.2
      omega
    · have eq : 64*H=81*P+179 := h.book
      omega
  have qHigh : 2*N+1≤Q := by omega
  have expensive : 8*N+5≤P := by omega
  by_cases four : a=4
  · by_cases limited : r≤3
    · rw [four] at last
      exact Or.inl (four_after_short_ones large ⟨hlo,hcap⟩ origin along last (by omega))
    · exact Or.inr (Or.inl ⟨expensive,tightH,r,a,by omega,a3,fun _ => by omega,ones,qHigh,last,total⟩)
  by_cases short : r≤2
  · by_cases three : a=3
    · rw [three] at last
      have runShort : r=1 ∨ r=2 := by omega
      obtain ⟨actual,admit,rank⟩ :=
        Q81RechargeActivation.short_ones_then_three large ⟨hlo,hcap⟩ origin along last runShort
      exact Or.inl (Or.inr ⟨Q,_,_,_,actual,by omega,Or.inl admit⟩)
    have fifth : 5≤a := by omega
    have qBook : 32*Q≤3*A+1 :=
      last.book ▸ Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) fifth)
    have aBook : 2^r*A=3^r*H+(3^r-2^r) := along.book
    have split : r=1 ∨ r=2 := by omega
    rcases split with eq|eq <;> rw [eq] at aBook <;>
      simp only [Nat.reducePow,Nat.reduceSub,Nat.mul_one] at aBook <;> omega
  exact Or.inr (Or.inl ⟨expensive,tightH,r,a,by omega,a3,fun _ => four,ones,qHigh,last,total⟩)

end CollatzCharacterBridge.Q81GrowingOneDecision
