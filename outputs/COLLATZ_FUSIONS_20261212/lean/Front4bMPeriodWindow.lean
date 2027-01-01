import Front4bNegativePeriod

namespace CollatzCharacterBridge.Front4bMPeriodWindow

open StagedCylinder (Segment compose)
open Front4bNegativePeriod (RepeatM cost reserve repeatBook repeatReserve)

set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1000

private abbrev P : Nat := 4194304
private abbrev A : Nat := 4782969

/-- A nonempty path of episodes `M^q L`. The indices count all blocks and
    all ruptures, respectively. Each edge carries its physical book. -/
inductive Episodes : Nat → Nat → Nat → Nat → Prop where
  | single : RepeatM x q z B → Segment z y 14 23 cost → Episodes x y (q+1) 1
  | extend : Episodes x y t d → RepeatM y q z B → Segment z w 14 23 cost →
      Episodes x w (t+(q+1)) (d+1)

private theorem oneEpisodeBook {x z y q B : Nat} (run : RepeatM x q z B)
    (edge : Segment z y 14 23 cost) : ∃ C, Segment x y (14*(q+1)) (22*(q+1)+1) C := by
  refine ⟨3^14*B+2^(22*q)*cost, ?_⟩
  simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.reduceAdd] using
    compose (repeatBook run) edge

/-- Recover the path book for composition with the original history. -/
theorem episodesBook {x y t d : Nat} (path : Episodes x y t d) :
    ∃ B, Segment x y (14*t) (22*t+d) B := by
  induction path with
  | single run edge => exact oneEpisodeBook run edge
  | @extend y t d q z B w _ run edge ih =>
    obtain ⟨beforeCost, before⟩ := ih
    obtain ⟨afterCost, after⟩ := oneEpisodeBook run edge
    refine ⟨3^(14*(q+1))*beforeCost+2^(22*t+d)*afterCost, ?_⟩
    simpa only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      compose before after

private theorem ruptureReserve {x y : Nat} (edge : Segment x y 14 23 cost) :
    (2*P)*reserve y=A*reserve x+P*cost := by
  have book : (2*P)*y=A*x+cost := edge.book
  clear edge
  simp only [reserve, cost, P, A, Nat.reduceMul, Nat.mul_add] at book ⊢
  omega

private theorem reserveLarge {x y m : Nat} (book : (P*m)*y=A*x+cost) :
    20000*cost < reserve x := by
  have sum : reserve x+P*x=P*(m*y) := by
    rw [←Nat.mul_assoc, book]
    simp only [reserve, cost, P, A]
    omega
  have zero : reserve x%P=0 := by
    simpa only [Nat.add_mul_mod_self_left, Nat.mul_mod_right] using congrArg (· % P) sum
  have inverse : (5603017*588665)%P=1 := by decide
  have offset : (5603017*cost+585963)%P=0 := by decide
  have scaledZero : (5603017*reserve x)%P=0 := by
    rw [Nat.mul_mod, zero, Nat.mul_zero, Nat.zero_mod]
  have left : (5603017*reserve x+585963)%P=585963 := by
    rw [Nat.add_mod, scaledZero, Nat.zero_add, Nat.mod_mod]
    decide
  have right : (5603017*reserve x+585963)%P=x%P := by
    have expand : 5603017*reserve x+585963 =
        (5603017*588665)*x+(5603017*cost+585963) := by
      simp only [reserve, Nat.mul_add, Nat.mul_assoc]
      rw [Nat.add_assoc]
    rw [expand, Nat.add_mod, Nat.mul_mod (5603017*588665), inverse, offset,
      Nat.one_mul, Nat.add_zero, Nat.mod_mod, Nat.mod_mod]
  have minX : 585963≤x := (right.symm.trans left) ▸ Nat.mod_le x P
  simp only [reserve, cost, Nat.reduceMul]
  omega

private theorem oneEpisode {x z y q B : Nat} (run : RepeatM x q z B)
    (edge : Segment z y 14 23 cost) :
    (2*P^(q+1))*reserve y=A^(q+1)*reserve x+P^(q+1)*cost := by
  have repeated := repeatReserve (x:=x) (y:=z) (q:=q) (B:=B) run
  rw [Nat.pow_mul, Nat.pow_mul, show (2:Nat)^22=P by decide,
    show (3:Nat)^14=A by decide] at repeated
  calc
    _ = P^q*((2*P)*reserve y) := by rw [Nat.pow_succ]; ac_rfl
    _ = P^q*(A*reserve z+P*cost) := by rw [ruptureReserve edge]
    _ = A*(P^q*reserve z)+P^(q+1)*cost := by
      rw [Nat.mul_add, Nat.pow_succ]; ac_rfl
    _ = _ := by simp only [repeated, Nat.pow_succ]; ac_rfl

private theorem oneBounds {x z y q B : Nat} (run : RepeatM x q z B)
    (edge : Segment z y 14 23 cost) :
    A^(q+1)*reserve x < (2*P^(q+1))*reserve y ∧
      (40000*P^(q+1))*reserve y < (20001*A^(q+1))*reserve x := by
  have book := oneEpisode run edge
  have pPos : 0<P^(q+1) := Nat.pow_pos (by decide)
  have large : 20000*cost < reserve x := by
    cases run with
    | nil => exact reserveLarge (m:=2) edge.book
    | push first _ => exact reserveLarge (m:=1) first.book
  refine ⟨?_, ?_⟩
  · rw [book]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos pPos (by decide))
  have paid : P^(q+1)*(20000*cost)<A^(q+1)*reserve x :=
    Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by decide : P≤A) _) large
      (Nat.pow_pos (by decide))
  calc
    _ = 20000*((2*P^(q+1))*reserve y) := by
      rw [show (40000:Nat)=20000*2 by decide]; ac_rfl
    _ = 20000*(A^(q+1)*reserve x)+P^(q+1)*(20000*cost) := by
      rw [book, Nat.mul_add]; ac_rfl
    _ < 20000*(A^(q+1)*reserve x)+A^(q+1)*reserve x := Nat.add_lt_add_left paid _
    _ = _ := by
      simp only [show (20001:Nat)=20000+1 by decide, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]

private theorem multiplyStrict {a b c d X Y Z : Nat}
    (first : a*Y<b*X) (next : c*Z<d*Y) (positive : 0<d) : (a*c)*Z<(b*d)*X := by
  calc
    _ = a*(c*Z) := Nat.mul_assoc ..
    _ ≤ a*(d*Y) := Nat.mul_le_mul_left _ (Nat.le_of_lt next)
    _ = d*(a*Y) := by ac_rfl
    _ < d*(b*X) := Nat.mul_lt_mul_of_pos_left first positive
    _ = _ := by ac_rfl

theorem episodesBounds {x y t d : Nat} (path : Episodes x y t d) :
    A^t*reserve x < (2^d*P^t)*reserve y ∧
      (40000^d*P^t)*reserve y < (20001^d*A^t)*reserve x := by
  induction path with
  | single run edge => simpa only [Nat.pow_one] using oneBounds run edge
  | extend _ run edge ih =>
    have step := oneBounds run edge
    have lower := multiplyStrict step.1 ih.1 (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    have upper := multiplyStrict ih.2 step.2 (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    constructor
    · simpa only [Nat.pow_add, Nat.pow_one, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using lower
    · simpa only [Nat.pow_add, Nat.pow_one, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using upper

theorem circuitPowers {x t d : Nat} (path : Episodes x x t d) :
    A^t<2^d*P^t ∧ 40000^d*P^t<20001^d*A^t := by
  have bounds := episodesBounds path
  exact ⟨Nat.lt_of_mul_lt_mul_right bounds.1, Nat.lt_of_mul_lt_mul_right bounds.2⟩

private theorem transportPowerBound {a b l r n m : Nat} (ha : b≤a) (aPos : 0<a)
    (count : n≤m) (bound : l*a^m≤r*b^m) : l*a^n≤r*b^n := by
  let k := m-n
  have split : m=n+k := by dsimp [k]; omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=k) aPos)
  calc
    _ = l*a^m := by rw [split, Nat.pow_add]; ac_rfl
    _ ≤ r*b^m := bound
    _ = b^k*(r*b^n) := by rw [split, Nat.pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)

private theorem lowerComparison : 20001^119*A^628 < (40000:Nat)^119*P^628 := by decide
private theorem upperComparison : (2:Nat)^18*P^95 < A^95 := by decide

theorem circuitWindow {x t d : Nat} (path : Episodes x x t d) :
    628*d<119*t ∧ 18*t<95*d := by
  have powers := circuitPowers path
  have nonempty : d≠0 := by cases path <;> omega
  constructor
  · apply Nat.lt_of_not_ge
    intro weak
    have comparison := Nat.pow_le_pow_left (Nat.le_of_lt lowerComparison) d
    have fixed : 20001^(d*119)*A^(628*d)≤40000^(d*119)*P^(628*d) := by
      simpa only [Nat.mul_pow, ←Nat.pow_mul, Nat.mul_comm 119 d] using comparison
    have inconsistent := transportPowerBound (by decide : P≤A) (by decide : 0<A) weak fixed
    have raised := Nat.pow_lt_pow_left powers.2 (by decide : 119≠0)
    exact (Nat.not_lt_of_ge inconsistent) (by
      simpa only [Nat.mul_pow, ←Nat.pow_mul, Nat.mul_comm t 119] using raised)
  · apply Nat.lt_of_not_ge
    intro weak
    have strict := Nat.pow_lt_pow_left powers.1 (by decide : 18≠0)
    have raised : 1*A^(18*t)≤2^(d*18)*P^(18*t) := by
      simpa only [Nat.one_mul, Nat.mul_pow, ←Nat.pow_mul, Nat.mul_comm t 18] using Nat.le_of_lt strict
    have padded := transportPowerBound (by decide : P≤A) (by decide : 0<A) weak raised
    have inconsistent : A^(95*d)≤2^(d*18)*P^(95*d) := by
      simpa only [Nat.one_mul] using padded
    have comparison := Nat.pow_lt_pow_left upperComparison nonempty
    exact (Nat.not_lt_of_ge inconsistent) (by
      simpa only [Nat.mul_pow, ←Nat.pow_mul, Nat.mul_comm 18 d] using comparison)

theorem minEpisodesOfWindow {t d : Nat} (low : 628*d<119*t) (high : 18*t<95*d) : 137≤d := by
  omega

theorem noShortCircuit {x t d : Nat} (path : Episodes x x t d) : 137≤d :=
  minEpisodesOfWindow (circuitWindow path).1 (circuitWindow path).2

end CollatzCharacterBridge.Front4bMPeriodWindow
