import Q81NexoFrontier
import Q81RechargeDoseClosure

namespace CollatzCharacterBridge.Q81BreakTwoBank

open StagedCylinder (Segment compose)
open FixedSourceRun (Ones)
open TwosCompression (Twos)
open A2LongDosePhysicalWordBridge (twos_segment_of_word)
open Q81NexoFrontier (tailCost tailCost_identity)
open Q81RechargeDoseClosure (Settled)

set_option maxHeartbeats 1400000
set_option maxRecDepth 15000

private theorem additive {r : Nat} :
    3 * (3^r * 1993 + 2^11 * (3^r - 2^r)) + 2^(11+r) = tailCost r := by
  have hp : (2 : Nat)^r ≤ 3^r := Nat.pow_le_pow_left (by decide) r
  have hs := Nat.sub_add_cancel hp
  have hc := tailCost_identity r
  rw [Nat.pow_add (a := 2) 11 r]
  change 3 * (3^r * 1993 + 2048 * (3^r - 2^r)) + 2048 * 2^r = tailCost r
  omega

/-- Changing the final valuation from 3 to 2 changes only the division clock. -/
theorem physical_tail {Q X R r : Nat} (pre : Segment Q X 6 11 1993)
    (ones : Ones X r) (last : Segment (orbit X r) R 1 2 1) :
    Segment Q R (r+7) (r+13) (tailCost r) := by
  have xp : 0<X := by
    have h := pre.book
    change 2048*X=729*Q+1993 at h
    omega
  have xo : X%2=1 := by
    rw [←A2Header.physical_endpoint pre.physical]
    exact step_odd _
  have run := A2HalfAdaptive.ones_segment X r xp xo ones
  have joined := compose (compose pre run) last
  have hj : 6+r+1=r+7 := by omega
  have hs : 11+r+2=r+13 := by omega
  simpa only [Nat.pow_one, Nat.mul_one, hj, hs, additive] using joined

theorem rupture_phase {Q X R r : Nat} (pre : Segment Q X 6 11 1993)
    (ones : Ones X r) (last : Segment (orbit X r) R 1 2 1) : R%9=4 := by
  have xphase : X%9=8 := by
    have h := pre.book
    change 2048*X=729*Q+1993 at h
    omega
  have runPhase : ∀ i, i≤r → orbit X i % 9 = 8 := by
    intro i
    induction i with
    | zero => intro _; simpa using xphase
    | succ i ih =>
      intro hi
      have h := ones i (by omega)
      have prior := ih (by omega)
      omega
  have phase := runPhase r (Nat.le_refl r)
  have eq : 4*R=3*orbit X r+1 := last.book
  omega

/-- The first two run lengths activate the existing finite-bank consumer
without requiring a future valuation or a lower bound on the bank length. -/
theorem close_short {N Q X R r j S B : Nat} (big : 32≤N) (lo : 8*N≤Q)
    (hi : Q<9*N) (hist : Segment N Q j S B) (pre : Segment Q X 6 11 1993)
    (ones : Ones X r) (last : Segment (orbit X r) R 1 2 1) (short : r≤1) :
    Settled N Q := by
  have tail := physical_tail pre ones last
  have h := tail.book
  have cap : 2*R<9*N := by
    rcases (show r=0 ∨ r=1 by omega) with hz|ho
    · subst r
      change 8192*R=2187*Q+8027 at h
      omega
    · subst r
      change 16384*R=6561*Q+28177 at h
      omega
  have hr := A2Header.physical_endpoint last.physical
  exact Q81RechargeDoseClosure.finish_bank big (by omega) (rupture_phase pre ones last)
    cap (compose hist tail) (hr ▸ step_pos _) (hr ▸ step_odd _)

private theorem scaled_base (k : Nat) :
    3^(5*k+8)≤2^(8*k+13) ∧ 3^(5*k+10)≤2^(8*k+16) := by
  have order : (3 : Nat)^(5*k)≤2^(8*k) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) k
  constructor
  · rw [Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul order (by decide)
  · rw [Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul order (by decide)

private theorem bank_slope (r m : Nat) (long : 3*r/2≤m) :
    3 * (3^(r+7) * 3^m) ≤ 2^(r+13)*4^m := by
  let k := r/2
  let e := r%2
  let m₀ := 3*k+e
  have hr : r=2*k+e := by dsimp [k,e]; omega
  have hl : m₀≤m := by dsimp [m₀]; omega
  let d := m-m₀
  have hm : m=m₀+d := by dsimp [d]; omega
  have base : 3^(r+m₀+8)≤2^(r+13+2*m₀) := by
    rcases (show e=0 ∨ e=1 by dsimp [e]; omega) with zero|one
    · have h₁ : r+m₀+8=5*k+8 := by dsimp [m₀]; omega
      have h₂ : r+13+2*m₀=8*k+13 := by dsimp [m₀]; omega
      rw [h₁,h₂]
      exact (scaled_base k).1
    · have h₁ : r+m₀+8=5*k+10 := by dsimp [m₀]; omega
      have h₂ : r+13+2*m₀=8*k+16 := by dsimp [m₀]; omega
      rw [h₁,h₂]
      exact (scaled_base k).2
  have split₁ : r+m+8=(r+m₀+8)+d := by omega
  have split₂ : r+13+2*m=(r+13+2*m₀)+2*d := by omega
  have order : (3 : Nat)^d≤2^(2*d) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) d
  have bound : 3^(r+m+8)≤2^(r+13+2*m) := by
    rw [split₁,split₂,Nat.pow_add 3 (r+m₀+8) d,Nat.pow_add 2 (r+13+2*m₀) (2*d)]
    exact Nat.mul_le_mul base order
  have l : 3 * (3^(r+7)*3^m)=3^(r+m+8) := by
    rw [←Nat.pow_add, Nat.mul_comm 3, ←Nat.pow_succ]
    congr 1 <;> omega
  have h : (4 : Nat)^m=2^(2*m) := by
    rw [Nat.pow_mul]
  rw [l,h,←Nat.pow_add]
  exact bound

private theorem bank_cap {Q R V r m : Nat} (tail : Segment Q R (r+7) (r+13) (tailCost r))
    (bank : Segment R V m (2*m) (4^m-3^m)) (long : 3*r/2≤m) : 3*V≤Q+9 := by
  let D := 2^(r+13)
  let F := 3^(r+7)
  let M := 4^m
  let G := 3^m
  have hcost : tailCost r≤6*F := by
    dsimp [F]
    rw [Nat.add_comm r 7, Nat.pow_add]
    have hc := tailCost_identity r
    change tailCost r≤6*(2187*3^r)
    omega
  have book : D*R=F*Q+tailCost r := tail.book
  have price : D*R≤F*(Q+6) := by
    rw [book,Nat.mul_add]
    have eq : F*6=6*F := by ac_rfl
    rw [eq]
    exact Nat.add_le_add_left hcost _
  have contract : M*V≤G*R+M := by
    have eq : M*V=G*R+(M-G) := by
      have h : (4 : Nat)^m=2^(2*m) := by rw [Nat.pow_mul]
      simpa only [D,F,M,G,h] using bank.book
    rw [eq]
    exact Nat.add_le_add_left (Nat.sub_le _ _) _
  have slope : 3*(F*G)≤D*M := bank_slope r m long
  have product : (D*M)*(3*V)≤(D*M)*(Q+9) := calc
    _ = (3*D)*(M*V) := by ac_rfl
    _ ≤ (3*D)*(G*R+M) := Nat.mul_le_mul_left _ contract
    _ = (3*G)*(D*R)+3*(D*M) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ (3*G)*(F*(Q+6))+3*(D*M) := Nat.add_le_add_right (Nat.mul_le_mul_left _ price) _
    _ = (3*(F*G))*(Q+6)+3*(D*M) := by ac_rfl
    _ ≤ (D*M)*(Q+6)+3*(D*M) := Nat.add_le_add_right (Nat.mul_le_mul_right _ slope) _
    _ = _ := by
      rw [Nat.mul_comm 3 (D*M), ←Nat.mul_add]
  exact Nat.le_of_mul_le_mul_left product
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

private theorem bank_phase {R m : Nat} (phase : R%9=4) (run : Twos R m) :
    orbit R m % 3=1 := by
  cases m with
  | zero =>
    change R%3=1
    omega
  | succ m =>
    have h := run m (by omega)
    omega

private theorem bank_nonincrease {R m k : Nat} (run : Twos R m) (prior : k≤m) :
    orbit R m≤orbit R k := by
  induction m with
  | zero =>
    have eq : k=0 := by omega
    exact eq.symm ▸ Nat.le_refl _
  | succ m ih =>
    by_cases atEnd : k=m+1
    · exact atEnd.symm ▸ Nat.le_refl _
    have edge := run m (by omega)
    have weak : orbit R (m+1)≤orbit R m := by omega
    exact Nat.le_trans weak (ih (fun i hi => run i (by omega)) (by omega))

private theorem settle_exit {N Q V a j S B : Nat} (big : 32≤N) (lo : 8*N≤Q)
    (phase : V%3=1) (cap : 3*V+1<16*N) (toV : Segment N V j S B)
    (live : 1≤a) (other : a≠2) (exit : Segment V (step V) 1 a 1) :
    Settled N Q := by
  let Y := step V
  have full := compose toV exit
  by_cases one : a=1
  · have eq : 2*Y=3*V+1 := by simpa only [one,Nat.pow_one] using exit.book
    by_cases small : Y<N
    · exact Or.inl (Or.inl ⟨Y,_,_,_,step_pos V,step_odd V,small,full⟩)
    have admit : Front4bB8Debt.Admitted N Y := ⟨by omega,by omega,step_odd V,by omega⟩
    exact Or.inr ⟨Y,_,_,_,full,by omega,Or.inl admit⟩
  · have strong : 3≤a := by omega
    by_cases price : V<4*N+1
    · exact Or.inl (Or.inr (Q81HighConsumers.pay_quarter toV exit strong price))
    have scale (k : Nat) (bound : k≤a) : 2^k*Y≤3*V+1 := by
      rw [←exit.book]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2 : Nat)) bound)
    by_cases high : 4≤a
    · have h : 16*Y≤3*V+1 := scale 4 high
      exact Or.inl (Or.inl ⟨Y,_,_,_,step_pos V,step_odd V,by omega,full⟩)
    have h : 8*Y≤3*V+1 := scale 3 strong
    exact Or.inr ⟨Y,_,_,_,full,by omega,Or.inr
      (A2CertifiedLanding.reduce_window_certified (by omega) full (step_pos V) (step_odd V)
        (by omega))⟩

/-- A physical first non-two exit after a sufficiently long bank. The
bank is charged against the same Q it started from, and the original
book is composed before any payment or readmission is returned. -/
theorem close_long_bank {N Q X R r m a j S B : Nat} (big : 32≤N) (lo : 8*N≤Q)
    (hi : Q<9*N) (hist : Segment N Q j S B) (pre : Segment Q X 6 11 1993)
    (ones : Ones X r) (last : Segment (orbit X r) R 1 2 1)
    (run : Twos R m) (live : 1≤a) (other : a≠2)
    (exit : Segment (orbit R m) (step (orbit R m)) 1 a 1) (long : 3*r/2≤m) :
    Settled N Q := by
  have tail := physical_tail pre ones last
  have hr := A2Header.physical_endpoint last.physical
  have bank := twos_segment_of_word (hr ▸ step_pos _) (hr ▸ step_odd _) run
  have cap := bank_cap tail bank long
  have phase := bank_phase (rupture_phase pre ones last) run
  apply settle_exit big lo phase (by omega) (compose (compose hist tail) bank) live other exit

private theorem incoming_cap {N H Q : Nat} (big : 32≤N) (hi : H<9*N)
    (book : 256*Q=243*H+485) : 10*Q≤86*N := by
  have nominal : 256*Q≤2187*N+242 := by omega
  have last : 256*(10*Q)≤256*(86*N) := calc
    _ = 10*(256*Q) := by ac_rfl
    _ ≤ 10*(2187*N+242) := Nat.mul_le_mul_left 10 nominal
    _ ≤ _ := by
      clear nominal book hi
      omega
  exact Nat.le_of_mul_le_mul_left last (by decide)

private theorem two_large {Q R : Nat} (book : 32768*R=19683*Q+92723) : 1<R := by
  have nonzero : 92723≤32768*R := book ▸ Nat.le_add_left _ _
  clear book
  omega

private theorem two_cap {N Q R : Nat} (big : 32≤N) (qCap : 10*Q≤86*N)
    (book : 32768*R=19683*Q+92723) : 3*R+1<16*N := by
  have equality : 327680*(3*R+1)=59049*(10*Q)+3109370 := by omega
  have qUse := Nat.mul_le_mul_left 59049 qCap
  have price : 327680*(3*R+1)<327680*(16*N) := calc
    _ = _ := equality
    _ ≤ 59049*(86*N)+3109370 := Nat.add_le_add_right qUse _
    _ < _ := by
      clear equality qUse book qCap
      omega
  exact Nat.lt_of_mul_lt_mul_left price

/-- For r = 2, the actual incoming canonical (2,1,2,2,1) connector
from below 9N supplies the missing upper bound without relying on a
later valuation or requiring a long bank. -/
theorem close_two_from_high {N H Q R j S B : Nat} (big : 32≤N) (lo : 8*N≤Q)
    (hiH : H<9*N) (entry : Segment H Q 5 8 485)
    (hist : Segment N Q j S B) (tail : Segment Q R 9 15 92723)
    (phaseR : R%9=4) (odd : R%2=1) : Settled N Q := by
  have incoming : 256*Q=243*H+485 := entry.book
  have qCap := incoming_cap big hiH incoming
  have h : 32768*R=19683*Q+92723 := by
    simpa only [Nat.reducePow] using tail.book
  have rCap := two_cap big qCap h
  have largeR := two_large h
  obtain ⟨m,a,run,live,other,exit⟩ := Q81RunTwoFrontier.firstOther R largeR odd
  have shrink : orbit R m≤R := bank_nonincrease (k:=0) run (by omega)
  have bank := twos_segment_of_word (Nat.zero_lt_of_lt largeR) odd run
  have phase := bank_phase phaseR run
  have cap := Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 3 shrink) 1) rCap
  exact settle_exit big lo phase cap (compose (compose hist tail) bank) live other exit

end CollatzCharacterBridge.Q81BreakTwoBank
