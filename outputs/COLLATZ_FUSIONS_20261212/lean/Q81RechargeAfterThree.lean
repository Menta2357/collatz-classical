import Q81PureHighThree

namespace CollatzCharacterBridge.Q81RechargeAfterThree

open StagedCylinder (Segment compose)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open A2CertifiedLanding (PaidMeeting)
open Q81PureHighThree (Band Hop)

set_option maxHeartbeats 850000
set_option maxRecDepth 15000

private theorem terminalBits {x q a : Nat} (edge : Segment x q 1 a 1) :
    0<q ∧ q%2=1 := by
  rw [←A2Header.physical_endpoint edge.physical]
  exact ⟨step_pos _,step_odd _⟩

private theorem eighth {P V : Nat} (edge : Segment P V 1 3 1) :
    let w := (P-5)/8
    0<w ∧ w%2=1 ∧ P=8*w+5 := by
  have book : 8*V=3*P+1 := edge.book
  have odd := (terminalBits edge).2
  dsimp only
  omega

/-- A high pure hop with three ones followed by a real three meets
the new source at its very first return, with independent clocks. -/
theorem three_ones_eighth {N P V H Q j S B : Nat}
    (origin : Segment N P j S B) (first : Segment P V 1 3 1)
    (ones : Segment V H 3 3 19) (last : Segment H Q 1 3 1) (cap : H<9*N) :
    let w := (P-5)/8
    0<w ∧ w%2=1 ∧ w<N ∧
      Segment P Q 5 9 601 ∧ Segment N Q (j+5) (S+9) (243*B+2^S*601) ∧
      Segment w Q 5 6 227 ∧ PaidMeeting N := by
  let w := (P-5)/8
  obtain ⟨wp,wo,same⟩ := eighth first
  have pre : Segment P H 4 6 179 := compose first ones
  have hp : 64*H=81*P+179 := pre.book
  have price : w<N := by omega
  have tail : Segment P Q 5 9 601 := compose pre last
  have eq : 512*Q=243*P+601 := tail.book
  have auxEq : 64*Q=243*w+227 := by omega
  obtain ⟨qp,qo⟩ := terminalBits last
  have aux : Segment w Q 5 6 227 :=
    compile_word [1,1,1,2,1] wp wo qp qo (by simp [ValWord]) auxEq
  have main := compose origin tail
  exact ⟨wp,wo,price,tail,main,aux,⟨w,Q,_,_,_,_,_,_,wp,wo,price,qp,qo,main,aux⟩⟩

/-- The analogous two-ones hop needs the eighth-source price at the
previous high point P. -/
theorem two_ones_eighth {N P V H Q j S B : Nat}
    (origin : Segment N P j S B) (first : Segment P V 1 3 1)
    (ones : Segment V H 2 2 5) (last : Segment H Q 1 3 1) (cap : P<8*N+5) :
    let w := (P-5)/8
    0<w ∧ w%2=1 ∧ w<N ∧
      Segment P Q 4 8 179 ∧ Segment N Q (j+4) (S+8) (81*B+2^S*179) ∧
      Segment w Q 4 5 73 ∧ PaidMeeting N := by
  let w := (P-5)/8
  obtain ⟨wp,wo,same⟩ := eighth first
  have price : w<N := by omega
  have tail : Segment P Q 4 8 179 := compose (compose first ones) last
  have eq : 256*Q=81*P+179 := tail.book
  have auxEq : 32*Q=81*w+73 := by omega
  obtain ⟨qp,qo⟩ := terminalBits last
  have aux : Segment w Q 4 5 73 :=
    compile_word [1,1,2,1] wp wo qp qo (by simp [ValWord]) auxEq
  have main := compose origin tail
  exact ⟨wp,wo,price,tail,main,aux,⟨w,Q,_,_,_,_,_,_,wp,wo,price,qp,qo,main,aux⟩⟩

theorem two_ones_below_eight {N P V H : Nat} (band : Band N P)
    (first : Segment P V 1 3 1) (ones : Segment V H 2 2 5) : H<8*N ∧ H<P := by
  have pre : Segment P H 3 5 49 := compose first ones
  have book : 32*H=27*P+49 := pre.book
  obtain ⟨low,high⟩ := band
  omega

/-- Two completed pure high hops and a new physical three suffice
for payment. The conclusion does not need any periodicity. -/
theorem two_hops_then_three {N P H J R j S B : Nat}
    (origin : Segment N P j S B) (first : Hop N P H) (second : Hop N H J)
    (next : Segment J R 1 3 1) : PaidMeeting N := by
  obtain ⟨⟨pLo,pHi⟩,⟨hLo,hHi⟩,V,dose1,ones1|ones1⟩ := first
  · have pre : Segment P H 3 5 49 := compose dose1 ones1
    have equation : 32*H=27*P+49 := pre.book
    have hGuard : H<8*N+5 := by omega
    have historical := compose origin pre
    obtain ⟨_,⟨_,jHi⟩,W,dose2,ones2|ones2⟩ := second
    · exact (two_ones_eighth historical dose2 ones2 next hGuard).2.2.2.2.2.2
    · exact (three_ones_eighth historical dose2 ones2 next jHi).2.2.2.2.2.2
  · obtain ⟨_,_,W,dose2,_⟩ := second
    exact (three_ones_eighth origin dose1 ones1 dose2 hHi).2.2.2.2.2.2

/-- If the eighth source cannot be paid, a continuing three after a pure
hop necessarily comes from the two-ones hop with an expensive origin. -/
theorem unpaid_next_three {N P H Q j S B : Nat}
    (origin : Segment N P j S B) (hop : Hop N P H)
    (last : Segment H Q 1 3 1) (unpaid : ¬PaidMeeting N) :
    8*N+5≤P ∧ 27*N+23≤4*H ∧ H<8*N ∧ H%27=26 ∧
      Segment P H 3 5 49 ∧ Segment N Q (j+4) (S+8) (81*B+2^S*179) := by
  have phase := Q81PureHighThree.residue hop
  obtain ⟨pBand,⟨_,hCap⟩,V,dose,ones|ones⟩ := hop
  · have guard : 8*N+5≤P := by
      by_cases price : P<8*N+5
      · exact False.elim (unpaid (two_ones_eighth origin dose ones last price).2.2.2.2.2.2)
      · omega
    have lead : Segment P H 3 5 49 := compose dose ones
    have eq : 32*H=27*P+49 := lead.book
    have tail : Segment P Q 4 8 179 := compose lead last
    exact ⟨guard,by omega,(two_ones_below_eight pBand dose ones).1,phase,
      lead,compose origin tail⟩
  · exact False.elim (unpaid (three_ones_eighth origin dose ones last hCap).2.2.2.2.2.2)

/-- The first dose interrupting at most two ones after the unpaid three
returns to phase 4 mod 9. Two intervening ones put it above the quarter
window; zero or one keeps it strictly below that threshold. -/
theorem break_dose_window {N H Q W T r j S B : Nat}
    (origin : Segment N H j S B) (low : 27*N+23≤4*H) (cap : H<8*N)
    (first : Segment H Q 1 3 1) (ones : Segment Q W r r (3^r-2^r))
    (last : Segment W T 1 2 1) (short : r≤2) (still : W<6*N) :
    T%9=4 ∧ 2*T<9*N ∧ (r≤1 → T<4*N+1) ∧ (r=2 → 4*N+1≤T) ∧
    Segment N T (j+1+r+1) (S+3+r+2)
      (3*(3^r*(3*B+2^S)+2^(S+3)*(3^r-2^r))+2^(S+3+r)) := by
  have firstBook : 8*Q=3*H+1 := first.book
  have lastBook : 4*T=3*W+1 := last.book
  have route : Segment N T (j+1+r+1) (S+3+r+2)
      (3*(3^r*(3*B+2^S)+2^(S+3)*(3^r-2^r))+2^(S+3+r)) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose (compose (compose origin first) ones) last
  have window : 2*T<9*N := by omega
  have cases : r=0 ∨ r=1 ∨ r=2 := by omega
  have onesBook := ones.book
  refine ⟨?_,window,?_,?_,route⟩
  · rcases cases with eq|eq|eq <;> rw [eq] at onesBook <;>
      simp only [Nat.reducePow,Nat.reduceSub,Nat.one_mul,Nat.add_zero] at onesBook <;> omega
  · intro limited
    have split : r=0 ∨ r=1 := by omega
    rcases split with eq|eq <;> rw [eq] at onesBook <;>
      simp only [Nat.reducePow,Nat.reduceSub,Nat.one_mul,Nat.add_zero] at onesBook <;> omega
  · intro eq
    rw [eq] at onesBook
    have proof : 4*W=9*Q+5 := onesBook
    omega

end CollatzCharacterBridge.Q81RechargeAfterThree
