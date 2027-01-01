import MemoryControls
import MemoryRatio
import MersenneFreeBridge
import MersenneValleyVeto

namespace MemoryRecord
open TerrasClock (orbit orbit_add oddCount)
open CollatzCharacterBridge.CoberturaInverted
open R370GlobalLeastHard (Hard)
open MersenneValleyVeto (Corridor)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-- Only indices strictly below i are used. The paid point is found by inspection. -/
theorem close {i m v k n : Nat} (hm : 4 ≤ m) (entry : 9*i+7=2^m)
    (start : orbit (Y i) k=v) (ok : inspectPath i v n = true)
    (small : ∀ j < i, ¬Hard j) : ¬Hard i := by
  obtain ⟨d,h⟩ := hit ok
  have terminal : Converges (orbit v d) := by
    rcases h with one|paid
    · exact ⟨0,one⟩
    · exact MersenneFreeBridge.region small _ paid
  rw [←start, ←orbit_add] at terminal
  obtain ⟨b,hb⟩ := (converges_shift (Y i) (k+d)).mp terminal
  obtain ⟨a,ha⟩ := R370MersenneSecondAnchor.xConverges i m (by omega) entry
  exact fun bad => bad ⟨a,b,ha.trans hb.symm⟩

theorem four (small : ∀ j<1, ¬Hard j) : ¬Hard 1 :=
  close (m:=4) (k:=7) (by decide) (by decide) (by decide +kernel) test4 small

theorem ten (small : ∀ j<113, ¬Hard j) : ¬Hard 113 :=
  close (m:=10) (k:=14) (by decide) (by decide) (by decide +kernel) test10 small

theorem sixteen (small : ∀ j<7281, ¬Hard j) : ¬Hard 7281 :=
  close (m:=16) (k:=19) (by decide) (by decide) (by decide +kernel) test16 small

theorem descend {i m v k n : Nat} (hm : 4 ≤ m) (entry : 9*i+7=2^m)
    (start : orbit (Y i) k=v) (ok : inspectPath i v n = true)
    (bad : Hard i) : ∃ j < i, Hard j := by
  exact Classical.byContradiction fun none =>
    close hm entry start ok (fun j lt hj => none ⟨j,lt,hj⟩) bad

/-- If the finite gate is supplied, all record changes are founded on Nat.lt.
    This theorem does not claim that the gate holds everywhere. -/
theorem conditional {i m v k : Nat} (hm : 4 ≤ m) (entry : 9*i+7=2^m)
    (start : orbit (Y i) k=v) (pos : 0 < v) (price : 18 ≤ i)
    (gate : ∀ t, Record v t → 16*i < 9*(orbit v t+1) → ¬Resistant (orbit v t))
    (small : ∀ j < i, ¬Hard j) : ¬Hard i :=
  close hm entry start (succeeds price pos gate) small

/-- A least failure forces the same *one* record to have odd excess on every
    nonempty prefix, even with no bound on the number of steps. -/
theorem persistent {i m v k : Nat} (hm : 4 ≤ m) (entry : 9*i+7=2^m)
    (start : orbit (Y i) k=v) (price : 18 ≤ i)
    (small : ∀ j < i, ¬Hard j) (bad : Hard i) :
    ∃ t, Record v t ∧ 16*i < 9*(orbit v t+1) ∧
      (∀ j, orbit v t ≤ orbit (orbit v t) j) ∧
      (∀ n : Nat, 0<n → 5*n < 8*oddCount (orbit v t) n) ∧
      (22 ≤ m → ∀ n : Nat, 0<n → 306*n < 485*oddCount (orbit v t) n) := by
  have pos : ∀ j, 0 < orbit v j := by
    intro j
    rw [←start,←orbit_add]
    generalize k+j = l
    induction l with
    | zero => change 0<Y i; unfold Y; omega
    | succ l ih =>
      rw [TerrasClock.orbit_succ]
      unfold TerrasClock.shortcut; split <;> omega
  have first : ∃ b, ∃ t, orbit v t=b := ⟨v,0,rfl⟩
  classical
  let b := Nat.find first
  have visits : ∃ t, orbit v t=b := Nat.find_spec first
  let t := Nat.find visits
  have eq : orbit v t=b := Nat.find_spec visits
  have low : ∀ j, orbit v t ≤ orbit v j := fun j =>
    Nat.le_trans eq.le (show b ≤ orbit v j from Nat.find_min' first ⟨j,rfl⟩)
  have record : Record v t := by
    intro j lt
    have ne : orbit v j ≠ b := Nat.find_min visits lt
    have l := low j
    omega
  have off : 16*i < 9*(orbit v t+1) := by
    by_contra h
    have term : finish i (orbit v t) := Or.inr ⟨pos t,by omega⟩
    have run : inspectPath i (orbit v t) 0 = true := by simp [inspectPath,term]
    exact close hm entry (show orbit (Y i) (k+t) = orbit v t by rw [orbit_add,start]) run small bad
  have tail : ∀ j, orbit v t ≤ orbit (orbit v t) j := by
    intro j
    rw [←orbit_add]
    exact low _
  refine ⟨t,record,off,tail,fun n np => excess (by omega) np (fun j _ => tail j),?_⟩
  intro big
  have huge : 4194304 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) big
  exact sharp (by omega) tail

/-- Every forced excursion along the negative five cycle fits in a single
    memory allowance. It need not end in a descent. -/
theorem absorb {b g u : Nat} (hb : 0<b) (e : b+5=8^g*u) :
    3*g < budget b ∧ ∀ j ≤ 3*g, b ≤ orbit b j := by
  refine ⟨?_,(MersenneValleyRun.rise e).1⟩
  have hu : 1 ≤ u := by
    by_contra h
    rw [show u=0 by omega,Nat.mul_zero] at e
    omega
  have lo : 2^(3*g) ≤ b+5 := by
    rw [Nat.pow_mul,show (2:Nat)^3=8 by decide,e]
    exact Nat.le_mul_of_pos_right _ hu
  have top := (digits_spec (b:=b) (Nat.le_refl _)).1
  have cmp : 2^(3*g) < 2^(digits b b+3) := by
    rw [Nat.pow_add,show (2:Nat)^3=8 by decide]
    omega
  have gap : 3*g < digits b b + 3 := by
    by_contra h
    exact (Nat.not_lt_of_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega))) cmp
  have nz : 0 < digits b b := by
    by_contra h
    rw [show digits b b=0 by omega,Nat.pow_zero] at top
    omega
  unfold budget
  omega

theorem unbounded_prefix (a cut g : Nat) (phase : a=4 ∨ a=16) (positive : 0<g) :
    ∃ m i v, cut ≤ m ∧ m%1458=a ∧ MersenneNonminimal.Domain Corridor i m ∧
      orbit (Y i) (m+3)=v ∧ 16*i < 9*(v+1) ∧
      3*g < budget v ∧ ∀ j ≤ 3*g, v ≤ orbit v j := by
  obtain ⟨m,i,v,u,r,lb,entry,value,odd,eq⟩ :=
    MersenneValleyLift.valley a (cut+4) g phase positive
  have out : ¬Corridor m := fun h => by have := MersenneValleyVeto.corridor_mod h; omega
  have hi := Nat.pow_le_pow_left (by decide : (2:Nat) ≤ 3) m
  have size : 16*i < 9*(v+1) := by
    rw [Nat.pow_add,show (3:Nat)^2=9 by decide] at value
    omega
  exact ⟨m,i,v,by omega,r,⟨by omega,by omega,out,entry⟩,
    MersenneValleyVeto.physical entry (by omega) value, size, absorb (by omega) eq⟩
end MemoryRecord
