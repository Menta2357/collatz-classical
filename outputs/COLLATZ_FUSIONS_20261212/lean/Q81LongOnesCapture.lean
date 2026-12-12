import A2CertifiedLanding

namespace CollatzCharacterBridge.Q81LongOnesCapture

open A2Header (Physical physical_endpoint)
open StagedCylinder (Segment compose)
open FixedSourceRun (Ones)

set_option maxHeartbeats 850000
set_option maxRecDepth 15000

private theorem prepend_one {x y r : Nat} (edge : Segment x y 1 1 1)
    (run : Ones y r) : Ones x (r+1) := by
  have root := physical_endpoint edge.physical
  have shifted (i : Nat) : orbit x (i+1)=orbit y i := by
    rw [Nat.add_comm i 1,orbit_add,root]
  intro i hi
  cases i with
  | zero =>
    change 3*x+1=2*orbit x 1
    rw [root]
    exact edge.book.symm
  | succ i =>
    rw [shifted i,shifted (i+1)]
    exact run i (by omega)

private theorem connector_bounds {N Q X : Nat} (lower : 8*N≤Q)
    (upper : Q<9*N) (book : 2048*X=729*Q+1993) : 0<X ∧ X<4*N ∧ X%9=8 := by
  have residue := congrArg (fun n : Nat => n%9) book
  change (2048*X)%9=(729*Q+1993)%9 at residue
  rw [Nat.mul_mod 2048 X 9,Nat.add_mod (729*Q) 1993 9,Nat.mul_mod 729 Q 9] at residue
  simp only [Nat.reduceMod,Nat.zero_mul,Nat.zero_add] at residue
  refine ⟨by omega,by omega,?_⟩
  clear book lower upper
  omega

private theorem two_ones_lift {N X q : Nat} (price : X<4*N)
    (xPos : 0<X) (xOdd : X%2=1) (qBook : 9*q=X+1) :
    0<4*q-1 ∧ (4*q-1)%2=1 ∧ 4*q-1<2*N+1 ∧
      Segment (4*q-1) (6*q-1) 1 1 1 ∧ Segment (6*q-1) X 1 1 1 := by
  have vPos : 0<4*q-1 := by omega
  have vOdd : (4*q-1)%2=1 := by omega
  have aPos : 0<6*q-1 := by omega
  have aOdd : (6*q-1)%2=1 := by omega
  have first : 3*(4*q-1)+1=2*(6*q-1) := by omega
  have second : 3*(6*q-1)+1=2*X := by omega
  exact ⟨vPos,vOdd,by omega,
    ⟨Physical.edge vPos vOdd aPos aOdd (by decide) first,first.symm⟩,
    ⟨Physical.edge aPos aOdd xPos xOdd (by decide) second,second.symm⟩⟩

private theorem source_book_at_start {X q : Nat} (pos : 0<X) (qBook : 9*q=X+1) :
    9*(A2HalfAdaptive.half (4*q-1)+1)=2*(X+1) := by
  unfold A2HalfAdaptive.half
  omega

/-- The two-one lift into X supplies the half-source transport. Its
history is separate from the original history through Q. -/
theorem capture_at_strong_exit {N Q X R j S B r b : Nat}
    (lower : 8*N≤Q) (upper : Q<9*N)
    (history : Segment N Q j S B) (connector : Segment Q X 6 11 1993)
    (run : Ones X r) (strong : 3≤b)
    (rupture : Segment (orbit X r) R 1 b 1) :
    ∃ w, 9*(w+1)=2*(X+1) ∧ 0<w ∧ w%2=1 ∧ w<N ∧
      Segment N R (j+6+(r+1)) (S+11+(r+b))
        (3^(r+1)*(3^6*B+2^S*1993)+2^(S+11)*(3*(3^r-2^r)+2^r)) ∧
      Segment w R (r+3) (r+1+b) (3^(r+3)-2^(r+2)) := by
  have book : 2048*X=729*Q+1993 := connector.book
  obtain ⟨xPos,xCap,modX⟩ := connector_bounds lower upper book
  have xOdd : X%2=1 := by
    rw [←physical_endpoint connector.physical]
    exact step_odd _
  let q := (X+1)/9
  have qBook : 9*q=X+1 := by
    clear book lower upper
    dsimp only [q]
    omega
  let V := 4*q-1
  obtain ⟨vPos,vOdd,vCap,first,second⟩ := two_ones_lift xCap xPos xOdd qBook
  have lift := compose first second
  have start : orbit V 2=X := physical_endpoint lift.physical
  have shift (i : Nat) : orbit V (i+2)=orbit X i := by
    rw [Nat.add_comm i 2,orbit_add,start]
  have endClock : orbit V (r+1+2)=R := by
    rw [shift,orbit_add]
    exact physical_endpoint rupture.physical
  have factor : 3*orbit V (r+1+1)+1=2^b*orbit V (r+1+2) := by
    rw [show r+1+1=r+2 by omega,shift,endClock]
    exact rupture.book.symm
  obtain ⟨positive,odd,paid,_,source⟩ :=
    A2HalfAdaptive.local_capture N V (r+1) b vPos vOdd vCap
      (prepend_one first (prepend_one second run)) strong factor
  rw [endClock,(A2HalfAdaptive.cost_formulas (r+1)).2] at source
  have sourceEq : 9*(A2HalfAdaptive.half V+1)=2*(X+1) :=
    source_book_at_start xPos qBook
  have original := compose (compose history connector)
    (compose (A2HalfAdaptive.ones_segment X r xPos xOdd run) rupture)
  exact ⟨A2HalfAdaptive.half V,sourceEq,positive,odd,paid,
    by simpa only [Nat.pow_one,Nat.mul_one] using original,source⟩

theorem paid_meeting {N Q X R j S B r b : Nat}
    (lower : 8*N≤Q) (upper : Q<9*N)
    (history : Segment N Q j S B) (connector : Segment Q X 6 11 1993)
    (run : Ones X r) (strong : 3≤b)
    (rupture : Segment (orbit X r) R 1 b 1) :
    A2CertifiedLanding.PaidMeeting N := by
  obtain ⟨w,_,positive,odd,paid,orig,source⟩ :=
    capture_at_strong_exit lower upper history connector run strong rupture
  have last : orbit (orbit X r) 1=R := physical_endpoint rupture.physical
  have rPos : 0<R := last ▸ step_pos (orbit X r)
  have rOdd : R%2=1 := last ▸ step_odd (orbit X r)
  exact ⟨w,R,_,_,_,_,_,_,positive,odd,paid,rPos,rOdd,orig,source⟩

end CollatzCharacterBridge.Q81LongOnesCapture
