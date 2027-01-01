import Front4bB8Weak
import Front4bB8Debt

namespace CollatzCharacterBridge.Q81B8StrictStitch

open StagedCylinder (Segment compose)
open FixedSourceRun (Ones)
open TwosCompression (Twos)
open A2LongDoseStrictReentry (localCost localCost_le ratio_bound_ceiling)
open Front4bB8Debt (Admitted)

private theorem strictLinear {x z : Nat} (large : 59≤x)
    (bound : 256*z≤243*(x+1)+512) : z<x := by
  omega

private theorem belowAfterOne {x z r K : Nat} (large : 59≤x) (nonzero : 1≤r)
    (cutoff : (3*(r+1)+1)/2≤K)
    (tail : Segment x z (r+K+1) (r+2*K+1) (3*localCost r K+2^(r+2*K))) : z<x := by
  let u := 2^(r+2*K+1)
  let f := 3^(r+K+1)
  have ratio := ratio_bound_ceiling (by omega : 2≤r+1) cutoff
  change 256*3^(r+1+K)≤243*2^(r+1+2*K) at ratio
  have slope : 256*f≤243*u := by
    simpa only [f,u,show r+1+K=r+K+1 by omega,show r+1+2*K=r+2*K+1 by omega] using ratio
  have cost : 3*localCost r K+2^(r+2*K)≤f+2*u := by
    dsimp only [f,u]
    rw [Nat.pow_succ 3 (r+K),Nat.pow_succ 2 (r+2*K)]
    have maxCost := localCost_le r K
    omega
  have book : u*z=f*x+(3*localCost r K+2^(r+2*K)) := tail.book
  have bound : u*z≤f*(x+1)+2*u := by
    rw [book,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    exact Nat.add_le_add_left cost _
  have scaled : u*(256*z)≤u*(243*(x+1)+512) := by
    calc
      _ = 256*(u*z) := by ac_rfl
      _ ≤ 256*(f*(x+1)+2*u) := Nat.mul_le_mul_left _ bound
      _ = (256*f)*(x+1)+512*u := by
        rw [Nat.mul_add]
        change _ = _+(256*2)*u
        ac_rfl
      _ ≤ (243*u)*(x+1)+512*u := Nat.add_le_add_right (Nat.mul_le_mul_right _ slope) _
      _ = _ := by rw [Nat.mul_add u (243*(x+1)) 512]; ac_rfl
  exact strictLinear large (Nat.le_of_mul_le_mul_left scaled (Nat.pow_pos (by decide)))

private theorem phaseAfterDoses {x K : Nat} (twos : Twos x K) (long : 2≤K) :
    orbit x K%9=1 := by
  have first := twos (K-2) (by omega)
  have last := twos (K-1) (by omega)
  rw [show K-2+1=K-1 by omega] at first
  rw [show K-1+1=K by omega] at last
  have book : 16*orbit x K=9*orbit x (K-2)+7 := by omega
  clear first last twos
  omega

private theorem phaseAfterOne {P Q : Nat} (phase : P%9=1) (book : 2*Q=3*P+1) :
    Q%9=2 := by omega

private theorem widthForB8 {N x z : Nat} (window : x<2*N+1) (below : z<x) :
    z<8*N := by omega

/-- A physical run of ones, sufficiently many twos, and a final one
land strictly below the current pivot, with local and absolute books. -/
theorem a2ToB8 {N x z j S B r K : Nat} (large : 59≤x) (odd : x%2=1)
    (window : x<2*N+1) (history : Segment N x j S B)
    (ones : Ones x r) (twos : Twos (orbit x r) K)
    (one : Segment (orbit x (r+K)) z 1 1 1)
    (nonzero : 1≤r) (cutoff : (3*(r+1)+1)/2≤K) :
    Segment x z (r+K+1) (r+2*K+1) (3*localCost r K+2^(r+2*K)) ∧
      Segment N z (j+(r+K+1)) (S+(r+2*K+1))
        (3^(r+K+1)*B+2^S*(3*localCost r K+2^(r+2*K))) ∧
      z<x ∧ (A2CertifiedLanding.Descended N ∨ (Admitted N z ∧ z-N<x-N)) := by
  have pre := A2LongDosePhysicalWordBridge.one_two_tail (by omega : 0<x) odd ones twos
  have tail : Segment x z (r+K+1) (r+2*K+1) (3*localCost r K+2^(r+2*K)) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose pre one
  have origin := compose history tail
  have below := belowAfterOne large nonzero cutoff tail
  have phaseP : orbit x (r+K)%9=1 := by
    rw [orbit_add]
    exact phaseAfterDoses twos (by omega)
  have phaseZ := phaseAfterOne phaseP one.book
  have bits : 0<z ∧ z%2=1 := by
    rw [←A2Header.physical_endpoint one.physical]
    exact ⟨step_pos _,step_odd _⟩
  refine ⟨tail,origin,below,?_⟩
  by_cases low : z<N
  · exact Or.inl ⟨z,_,_,_,bits.1,bits.2,low,origin⟩
  · have nz := Nat.le_of_not_gt low
    have width := widthForB8 window below
    exact Or.inr ⟨⟨nz,width,bits.2,phaseZ⟩,Nat.sub_lt_sub_right nz below⟩

/-- The reverse stitch retains the local strong exit and its absolute book
before the existing consumer classifies the landing. -/
theorem b8ToOutcome {N x z j S B p a : Nat} (large : 32≤N) (guard : Admitted N x)
    (history : Segment N x j S B) (twos : Twos x (p+1))
    (strongExit : Segment (orbit x (p+1)) z 1 a 1) (strong : 3≤a) :
    Segment x z (p+1+1) (2*(p+1)+a)
      (3*(4^(p+1)-3^(p+1))+2^(2*(p+1))) ∧
    Segment N z (j+(p+1)+1) (S+2*(p+1)+a)
      (3*(3^(p+1)*B+2^S*(4^(p+1)-3^(p+1)))+2^(S+2*(p+1))) ∧
      z<x ∧ Front4bB8Weak.Outcome N x := by
  obtain ⟨below,width,origin⟩ := Front4bB8Debt.afterTwosStrong guard history twos strongExit strong
  have xpos : 0<x := Nat.lt_of_lt_of_le (by omega : 0<N) guard.1
  have run := A2LongDosePhysicalWordBridge.twos_segment_of_word xpos guard.2.2.1 twos
  have tail : Segment x z (p+1+1) (2*(p+1)+a)
      (3*(4^(p+1)-3^(p+1))+2^(2*(p+1))) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose run strongExit
  have bits : 0<z ∧ z%2=1 := by
    rw [←A2Header.physical_endpoint strongExit.physical]
    exact ⟨step_pos _,step_odd _⟩
  exact ⟨tail,origin,below,Front4bB8Weak.consumeUnderThree large below width bits.1 bits.2 origin⟩

end CollatzCharacterBridge.Q81B8StrictStitch
