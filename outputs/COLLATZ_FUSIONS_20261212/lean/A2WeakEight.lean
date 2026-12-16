import QuarterTwoSix
import A2HalfAdaptive

namespace CollatzCharacterBridge.A2WeakEight

open A2Header (Physical)
open StagedCylinder (Segment compose)
open FixedSourceRun (Ones)

def sourceCost (k : Nat) : Nat := 3^4*(3^k-2^k)+2^k*331
def tailCost (k : Nat) : Nat := 3^2*(3^(k+2)-2^(k+2))+2^(k+2)*259
def source (k d : Nat) : Nat := 2^(k+1)*d-1

/-- The old paired centres both lift by x ↦ 4*x+1. Their first
valuations increase by two and the target states are the same. -/
theorem lifted_tails (m : Nat) : ∃ b, 1≤b ∧
    Segment (4*QuarterTwoSix.Y m+1) (QuarterTwoSix.endpoint m) 2 (8+b) 259 ∧
    Segment (4*QuarterTwoSix.S m+1) (QuarterTwoSix.endpoint m) 4 (8+b) 331 := by
  obtain ⟨b,hb,hf,hg⟩ := QuarterTwoSix.terminal_factors m
  have old := QuarterTwoSix.fixed_heads m
  have endStep := QuarterTwoSix.terminal_segments hb hf hg
  have p : Segment (4*QuarterTwoSix.Y m+1) (QuarterTwoSix.Z m) 1 8 1 := by
    constructor
    · apply Physical.edge
      all_goals simp (config := {failIfUnchanged := false}) only [QuarterTwoSix.Y,QuarterTwoSix.Z]
      all_goals omega
    · simp only [QuarterTwoSix.Y,QuarterTwoSix.Z]
      omega
  have q : Segment (4*QuarterTwoSix.S m+1) (QuarterTwoSix.A m) 1 4 1 := by
    constructor
    · apply Physical.edge
      all_goals simp (config := {failIfUnchanged := false}) only [QuarterTwoSix.S,QuarterTwoSix.A]
      all_goals omega
    · simp only [QuarterTwoSix.S,QuarterTwoSix.A]
      omega
  refine ⟨b,hb,compose p endStep.1,?_⟩
  have h := compose (compose (compose q old.2.2.1) old.2.2.2) endStep.2
  simpa only [show (4+1+1)+(b+2)=8+b by omega] using h

private theorem phase_eight {A S Z : Nat} (rel : A=9*S+8)
    (factor : 3*A+1=256*Z) (odd : Z%2=1) : S%512=293 := by
  have h : 27*S+25=256*Z := by omega
  have scaled : S+475+512*S=512*(19*(Z/2)+9)+256 := by omega
  omega

private theorem scaled_base (k c d : Nat) :
    2^(k+c)*d = (2^c)*(2^k*d) := by
  rw [Nat.pow_add]; ac_rfl

/-- The history starts at the original N, even if the pivot is much
higher than N. Both books and the genuine common endpoint are exposed. -/
theorem history_capture {N E j s B k d : Nat}
    (hist : Segment N E j s B) (height : E<4*N+1)
    (hd : 0<d) (base : E+1=2^(k+3)*d)
    (rupture : 3*orbit E (k+2)+1=256*orbit E (k+3)) :
    ∃ b Z, 1≤b ∧ 0<source k d ∧ (source k d)%2=1 ∧ source k d<N ∧
      4*source k d+3=E ∧
      Segment N Z (j+(k+4)) (s+(k+10+b)) (3^(k+4)*B+2^s*tailCost k) ∧
      Segment (source k d) Z (k+4) (k+8+b) (sourceCost k) := by
  let M := 2^k*d
  let H := 3^k*d
  have hM : 0<M := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  have hH : 0<H := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  have hbE : E+1=8*M := base.trans (scaled_base k 3 d)
  have hbw : source k d=2*M-1 := by rw [source,scaled_base]
  have hePos : 0<E := by omega
  have heOdd : E%2=1 := by omega
  have hwPos : 0<source k d := by omega
  have hwOdd : (source k d)%2=1 := by omega
  have hwPay : source k d<N := by omega
  have hwEq : 4*source k d+3=E := by omega
  have hform : E=2^(k+2+1)*d-1 := by
    rw [show k+2+1=k+3 by omega, ←base]
    omega
  have orig := FixedSourceRun.ones_prefix (k+2) d hd
  rw [←hform] at orig
  have src := FixedSourceRun.ones_prefix k d hd
  change orbit (source k d) k=2*3^k*d-1 ∧ Ones (source k d) k at src
  let Y := orbit E (k+2)
  let S := orbit (source k d) k
  have shapey : Y=18*H-1 := by
    change orbit E (k+2)=_
    rw [orig.1,Nat.pow_add 3 k 2]
    have hp : 2*(3^k*3^2)*d=18*(3^k*d) := by
      change 2*(3^k*9)*d=(2*9)*(3^k*d)
      ac_rfl
    rw [hp]
  have shapes : S=2*H-1 := by dsimp [S,H]; rw [src.1,Nat.mul_assoc]
  have rel : Y=9*S+8 := by omega
  have phase : S%512=293 := phase_eight rel rupture (orbit_odd E heOdd (k+3))
  let m := S/512
  have sEq : S=4*QuarterTwoSix.S m+1 := by dsimp [m,QuarterTwoSix.S]; omega
  have yEq : Y=4*QuarterTwoSix.Y m+1 := by
    have p := (QuarterTwoSix.fixed_relations m).1
    omega
  obtain ⟨b,hb,p,q⟩ := lifted_tails m
  rw [←sEq] at q
  rw [←yEq] at p
  have preO := A2HalfAdaptive.ones_segment E (k+2) hePos heOdd orig.2
  have preS := A2HalfAdaptive.ones_segment (source k d) k hwPos hwOdd src.2
  have oTail := compose preO p
  have sFull := compose preS q
  have hist' := compose hist oTail
  refine ⟨b,QuarterTwoSix.endpoint m,hb,hwPos,hwOdd,hwPay,hwEq,?_,?_⟩
  · simpa only [show k+2+2=k+4 by omega,show k+2+(8+b)=k+10+b by omega, tailCost] using hist'
  · simpa only [show k+(8+b)=k+8+b by omega,sourceCost] using sFull

theorem closes_under_IH {N E j s B k d : Nat}
    (hist : Segment N E j s B) (height : E<4*N+1)
    (hd : 0<d) (base : E+1=2^(k+3)*d)
    (rupture : 3*orbit E (k+2)+1=256*orbit E (k+3))
    (IH : ∀ w : Nat, 0<w → w%2=1 → w<N → ∃ i, orbit w i=1) :
    ∃ i, orbit N i=1 := by
  obtain ⟨_,_,_,hp,ho,hl,_,orig,src⟩ := history_capture hist height hd base rupture
  obtain ⟨i,hi⟩ := IH _ hp ho hl
  have meet := (A2Header.physical_endpoint orig.physical).trans
    (A2Header.physical_endpoint src.physical).symm
  have stay (a : Nat) : orbit 1 a=1 := by
    induction a with
    | zero => rfl
    | succ a ih =>
      change step (orbit 1 a)=1
      rw [ih]
      change oddPart 4=1
      exact (oddPart_quadruple 1).trans (oddPart_of_odd (by decide))
  refine ⟨j+(k+4)+i,?_⟩
  rw [orbit_add,meet,←orbit_add,Nat.add_comm (k+4) i,orbit_add,hi,stay]

/-- A run followed by the physical eight has no free reserve premise. -/
theorem reserve_from_word {E k : Nat} (odd : E%2=1) (run : Ones E (k+2))
    (rupture : 3*orbit E (k+2)+1=256*orbit E (k+3)) :
    ∃ d, 0<d ∧ d%2=1 ∧ E+1=2^(k+3)*d := by
  let d := oddPart (E+1)
  obtain ⟨hp,ho⟩ := oddPart_pos_and_odd (E+1) (by omega)
  change 0<d at hp
  change d%2=1 at ho
  obtain ⟨a,ha⟩ := oddPart_factor (E+1) (by omega)
  change E+1=2^a*d at ha
  have apos : 0<a := by
    by_cases zero : a=0
    · rw [zero,Nat.pow_zero,Nat.one_mul] at ha
      omega
    · omega
  let p := a-1
  have shape : a=p+1 := by dsimp [p]; omega
  have form : E=2^(p+1)*d-1 := by rw [shape] at ha; omega
  have known := FixedSourceRun.ones_prefix p d hp
  rw [←form] at known
  have powOdd : (3:Nat)^p%2=1 := by simp [Nat.pow_mod]
  have prodOdd : (3^p*d)%2=1 := by rw [Nat.mul_mod,powOdd,ho]
  have phase : orbit E p%4=1 := by
    rw [known.1, Nat.mul_assoc]
    omega
  have exactLen : k+2=p := by
    rcases Nat.lt_trichotomy (k+2) p with h | h | h
    · have h1 : 3*orbit E (k+2)+1=2*orbit E (k+3) := known.2 (k+2) h
      have same := h1.symm.trans rupture
      have target := orbit_pos E (by omega) (k+3)
      clear rupture h1
      omega
    · exact h
    · have h1 := run p h
      have target := orbit_odd E odd (p+1)
      omega
  have len : a=k+3 := by omega
  exact ⟨d,hp,ho,by simpa only [len] using ha⟩

theorem physical_word_closes_under_IH {N E j s B k : Nat}
    (hist : Segment N E j s B) (height : E<4*N+1) (odd : E%2=1)
    (run : Ones E (k+2)) (rupture : 3*orbit E (k+2)+1=256*orbit E (k+3))
    (IH : ∀ w : Nat, 0<w → w%2=1 → w<N → ∃ i, orbit w i=1) :
    ∃ i, orbit N i=1 := by
  obtain ⟨d,hd,_,factor⟩ := reserve_from_word odd run rupture
  exact closes_under_IH hist height hd factor rupture IH

end CollatzCharacterBridge.A2WeakEight
