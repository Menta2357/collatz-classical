import Front4bPeriodicWeakRepeat

namespace CollatzCharacterBridge.Front4bRechargeReturn

open StagedCylinder (Segment compose)
open Front4bPeriodicWeakRepeat (affinePhysicalRepeat historyCost reserve reserveStep)

set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

def potential (x : Nat) : Nat := 139*x+3767

private theorem macroPower (X : Nat → Nat) (m : Nat)
    (steps : ∀ i<m, Segment (X i) (X (i+1)) 7 11 3767) :
    2^(11*m)*potential (X m)=3^(7*m)*potential (X 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have front := ih (fun i hi => steps i (by omega))
    have tail := reserveStep (r:=7) (s:=11) (by decide : (2:Nat)^11≤3^7)
      (steps m (by omega))
    change 2^11*potential (X (m+1))=3^7*potential (X m) at tail
    rw [Nat.mul_succ 11, Nat.mul_succ 7, Nat.pow_add 2, Nat.pow_add 3]
    calc
      _ = 2^(11*m)*(2^11*potential (X (m+1))) := by ac_rfl
      _ = 2^(11*m)*(3^7*potential (X m)) := by rw [tail]
      _ = 3^7*(2^(11*m)*potential (X m)) := by ac_rfl
      _ = _ := by rw [front]; ac_rfl

/-- Transport from the same N through A and the m copies of M. At both
phase-10 endpoints this eliminates the physical heights in favor of q,
while the actual segment retains its clock and additive. -/
theorem phaseReturn {N U q q' j S B m : Nat} (X : Nat → Nat)
    (origin : Segment N U j S B) (a : Segment U (X 0) 2 3 5)
    (steps : ∀ i<m, Segment (X i) (X (i+1)) 7 11 3767)
    (initial : potential U=1024*q) (terminal : potential (X m)=1024*q') :
    2^(3+11*m)*q'+3^(7*m+1)=3^(7*m+2)*q ∧
      Segment N (X m) (j+(2+7*m)) (S+(3+11*m))
        (3^(2+7*m)*B+2^S*historyCost 7 11 3767 3 5 m) := by
  have history := (affinePhysicalRepeat (r:=7) (s:=11) (n:=m)
    (by decide : (2:Nat)^11≤3^7) (by decide : 0<3767) X a steps).2.2
  have aShift : 8*potential (X 0)+1024*3=9*potential U := by
    have edge := a.book
    change 8*X 0=9*U+5 at edge
    unfold potential
    omega
  have scaled :
      2^(3+11*m)*potential (X m)+(1024*3)*3^(7*m)=9*potential U*3^(7*m) := by
    calc
      _ = 8*(2^(11*m)*potential (X m))+(1024*3)*3^(7*m) := by
        rw [Nat.pow_add 2 3]
        change (8*2^(11*m))*potential (X m)+(1024*3)*3^(7*m)=_
        ac_rfl
      _ = 8*(3^(7*m)*potential (X 0))+(1024*3)*3^(7*m) := by
        rw [macroPower X m steps]
      _ = 3^(7*m)*(8*potential (X 0)+1024*3) := by
        rw [Nat.mul_add]
        ac_rfl
      _ = _ := by rw [aShift]; ac_rfl
  refine ⟨?_, compose origin history⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<1024)
  rw [initial, terminal] at scaled
  calc
    1024*(2^(3+11*m)*q'+3^(7*m+1)) =
        2^(3+11*m)*(1024*q')+(1024*3)*3^(7*m) := by
      rw [Nat.mul_add, Nat.pow_succ 3 (7*m)]
      ac_rfl
    _ = 9*(1024*q)*3^(7*m) := scaled
    _ = 1024*(3^(7*m+2)*q) := by
      rw [Nat.pow_add 3 (7*m) 2]
      change _ = 1024*((3^(7*m)*9)*q)
      ac_rfl

/-- A fixed period of the marked recharge blocks can be composed into one
physical segment. This consumer excludes an unbounded repetition of that
segment at a fixed checkpoint, even after an arbitrary physical prefix. -/
theorem noInfinitePeriod {N j S B r s C : Nat}
    (nonempty : 0<s) (scale : 2^s≤3^r) (positive : 0<C) (X : Nat → Nat)
    (origin : Segment N (X 0) j S B)
    (periods : ∀ i, Segment (X i) (X (i+1)) r s C) : False := by
  let cap := reserve r s C (X 0)
  have upper : 2^(s*cap)≤cap :=
    (affinePhysicalRepeat (n:=cap) scale positive X origin
      (fun i _ => periods i)).2.1
  have lower : cap≤s*cap := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right cap nonempty
  exact (Nat.not_lt_of_ge (Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) lower) upper))
    Nat.lt_two_pow_self

end CollatzCharacterBridge.Front4bRechargeReturn

#print axioms CollatzCharacterBridge.Front4bRechargeReturn.potential
#print axioms CollatzCharacterBridge.Front4bRechargeReturn.macroPower
#print axioms CollatzCharacterBridge.Front4bRechargeReturn.phaseReturn
#print axioms CollatzCharacterBridge.Front4bRechargeReturn.noInfinitePeriod
