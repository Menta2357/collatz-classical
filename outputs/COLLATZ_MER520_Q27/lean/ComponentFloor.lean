import StemBarrier
import Near163
namespace MCMinimum
open TerrasClock (orbit orbit_add)
open MCycle (same MemberMin)
set_option maxHeartbeats 1500000

theorem sameAt (y x n : Nat) : same y x ↔ same y (orbit x n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (MCycle.stepSame _ _)

theorem oddRun (d : Nat) : ∀ v w : Nat, v+1=2^d*w → orbit v d+1=3^d*w := by
  induction d with
  | zero => simp [orbit]
  | succ d ih =>
    intro v w h
    rw [Nat.pow_succ,Nat.mul_comm (2^d),Nat.mul_assoc] at h
    have := TerrasClock.shortcut_odd (by omega : v%2=1)
    rw [Nat.add_comm d,orbit_add,Nat.add_comm 1 d,Nat.pow_succ,Nat.mul_assoc]
    apply ih
    change TerrasClock.shortcut v+1=_
    rw [Nat.mul_left_comm]
    omega

/-- Incoming physical branch. There is no assumption about convergence. -/
theorem inverse {x l d w : Nat} (hd : 0<d) (e : 2^l*x+1=3^d*w) :
    ∃ v, 0<v ∧ v+1=2^d*w ∧ orbit v (d+l)=x := by
  have hw : 0<w := by
    by_cases hw : w=0
    · rw [hw,Nat.mul_zero] at e; omega
    omega
  have lo : 2≤2^d*w := by
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) hd) hw
    omega
  let v := 2^d*w-1
  have ve : v+1=2^d*w := by unfold v; omega
  have o := oddRun d v w ve
  refine ⟨v,by omega,ve,?_⟩
  rw [orbit_add, show orbit v d=2^l*x by omega,(pad _ _).1]

/-- Every member of the component inherits the very same lower bound. -/
theorem floorAll {y b x l d w : Nat} (least : MemberMin y b) (mem : same y x)
    (hd : 0<d) (e : 2^l*x+1=3^d*w) : b+1≤2^d*w := by
  obtain ⟨v,pos,form,hit⟩ := inverse hd e
  have := least.2.2 v pos ((sameAt y v (d+l)).mpr (hit.symm ▸ mem : same y (orbit v (d+l))))
  omega

theorem strictFloor {y b x l d : Nat} (least : MemberMin y b) (mem : same y x)
    (hd : 0<d) (div : 3^d ∣ 2^l*x+1) : 3^d*b<2^(l+d)*x := by
  obtain ⟨w,e⟩ := div
  have lo := Nat.mul_le_mul_left (3^d) (floorAll least mem hd e)
  rw [Nat.mul_add,Nat.mul_one, Nat.mul_left_comm (3^d) (2^d),←e,Nat.mul_add,
    Nat.mul_one,←Nat.mul_assoc,←Nat.pow_add,Nat.add_comm d l] at lo
  have := Nat.pow_lt_pow_left (by decide : 2<3) (by omega : d≠0)
  omega

theorem nearFilter {y b x : Nat} (least : MemberMin y b) (mem : same y x)
    (near : 1000000*x≤1000001*b) {l d : Nat} (hd : 0<d)
    (cheap : 1000001*2^(l+d)≤1000000*3^d) : ¬3^d ∣ 2^l*x+1 := by
  intro div
  have lo := strictFloor least mem hd div
  have contra : 1000000*(3^d*b)<1000000*(3^d*b) := by
    calc
      _ < 1000000*(2^(l+d)*x) := Nat.mul_lt_mul_of_pos_left lo (by decide)
      _ = 2^(l+d)*(1000000*x) := by ac_rfl
      _ ≤ 2^(l+d)*(1000001*b) := Nat.mul_le_mul_left _ near
      _ = (1000001*2^(l+d))*b := by ac_rfl
      _ ≤ (1000000*3^d)*b := Nat.mul_le_mul_right _ cheap
      _ = _ := by ac_rfl
  exact Nat.lt_irrefl _ contra

theorem residue {y b k : Nat} (least : MemberMin y b) (large : 4<b)
    (surv : MCycle.survive b) (near : 1000000*orbit b k≤1000001*b) :
    (k=0 ∧ b%3=0) ∨ orbit b k%36=7 ∨ orbit b k%36=19 := by
  have mem := (sameAt y b k).mp least.2.1
  have lo := least.2.2 _ (positive least.1 k) mem
  by_cases unit : orbit b k%3≠0
  · exact Or.inr (Near163.tight _ b _ large least.2.2 (MCycle.stepSame _) mem near lo unit)
  left
  cases k with
  | zero => exact ⟨rfl,by rw [orbit] at unit;omega⟩
  | succ k =>
    have four : b%4=3 := by unfold MCycle.survive at surv; omega
    have eq : ∀ n, Near163.iter b n=orbit b n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Near163.iter,ih];rfl
    have h := Near163.later b k four
    rw [eq] at h
    exact False.elim (unit h)
end MCMinimum
