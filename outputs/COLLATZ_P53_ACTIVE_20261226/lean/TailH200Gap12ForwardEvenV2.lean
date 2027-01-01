import TailH200Gap12RouterV4
import TailTerminalReverseTwoRouter
namespace TailH200Gap12ForwardEvenV2
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Direct27 (oddPrefix)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def Forward5 (u : Nat) := Converges u → Converges (3*u+5)
def Forward8 (v : Nat) := Converges v → Converges (9*v+8)
def Forward4 (q : Nat) := Converges q → Converges (9*q+4)
def Forward2 (q : Nat) := Converges q → Converges (9*q+2)
private theorem transport (a b x y k : Nat) (L : orbit a k=x) (R : orbit b k=y) :
    (Converges a→Converges b) ↔ (Converges x→Converges y) := by
  have p := converges_shift a k
  have q := converges_shift b k
  rw [L] at p
  rw [R] at q
  exact ⟨fun h c => q.mpr (h (p.mp c)),fun h c => q.mp (h (p.mpr c))⟩
theorem even5 (v : Nat) : Forward5 (2*v) ↔ Forward8 v := by
  have L := meet_sound ⟨0,2⟩ 1 ⟨0,1⟩ 0 (by decide +kernel) v
  have R := meet_sound ⟨5,6⟩ 1 ⟨8,9⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at L R
  simp only [Nat.zero_add,Nat.one_mul] at L
  have E : 3*(2*v)+5=5+6*v := by omega
  unfold Forward5 Forward8
  rw [E]
  exact transport _ _ _ _ _ L (by simpa only [Nat.add_comm] using R)

theorem oddRun (k d : Nat) (hd : 0<d) :
    Forward8 (2^k*d-1) ↔ Forward8 (3^k*d-1) := by
  have L := (oddPrefix k d hd).1
  have R := (oddPrefix k (9*d) (by omega)).1
  have pos2 := Nat.mul_pos (Nat.pow_pos (n:=k) (by decide : 0<2)) hd
  have pos3 := Nat.mul_pos (Nat.pow_pos (n:=k) (by decide : 0<3)) hd
  have e : 9*(2^k*d-1)+8=2^k*(9*d)-1 := by rw [show 2^k*(9*d)=9*(2^k*d) by ac_rfl];omega
  have f : 9*(3^k*d-1)+8=3^k*(9*d)-1 := by rw [show 3^k*(9*d)=9*(3^k*d) by ac_rfl];omega
  unfold Forward8
  rw [e,f]
  exact transport _ _ _ _ _ L R

theorem half8 (q : Nat) : Forward8 (2*q) ↔ Forward4 q := by
  have L := meet_sound ⟨0,2⟩ 1 ⟨0,1⟩ 0 (by decide +kernel) q
  have R := meet_sound ⟨8,18⟩ 1 ⟨4,9⟩ 0 (by decide +kernel) q
  dsimp only [Prog.at] at L R
  simp only [Nat.zero_add,Nat.one_mul] at L
  unfold Forward8 Forward4
  rw [show 9*(2*q)+8=8+18*q by omega]
  exact transport _ _ _ _ _ L (by simpa only [Nat.add_comm] using R)

theorem fourEven (v : Nat) : Forward4 (2*v) ↔ Forward2 v := by
  have L := meet_sound ⟨0,2⟩ 1 ⟨0,1⟩ 0 (by decide +kernel) v
  have R := meet_sound ⟨4,18⟩ 1 ⟨2,9⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at L R
  simp only [Nat.zero_add,Nat.one_mul] at L
  unfold Forward4 Forward2
  rw [show 9*(2*v)+4=4+18*v by omega]
  exact transport _ _ _ _ _ L (by simpa only [Nat.add_comm] using R)

theorem fourOdd (v : Nat) : Forward4 (2*v+1) ↔ Forward2 (3*v+2) := by
  have L := meet_sound ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) v
  have R := meet_sound ⟨13,18⟩ 1 ⟨20,27⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at L R
  unfold Forward4 Forward2
  rw [show 2*v+1=1+2*v by omega,show 9*(1+2*v)+4=13+18*v by omega,
      show 3*v+2=2+3*v by omega,show 9*(2+3*v)+2=20+27*v by omega]
  exact transport _ _ _ _ _ L R

theorem fourIndex (q : Nat) (hq : q%3=1) :
    ∃ i, 2*q+1≤12*(i+1) ∧ (Forward4 q ↔ Transfer i) := by
  by_cases e : q%2=0
  · let v := q/2
    have eq : q=2*v := by unfold v;omega
    have vm : v%3=2 := by omega
    let i := v/3
    have ev : v=3*i+2 := by unfold i;omega
    refine ⟨i,by omega,?_⟩
    rw [eq,fourEven]
    unfold Forward2
    rw [ev]
    change (Converges (3*i+2) → Converges (9*(3*i+2)+2)) ↔ _
    rw [show 9*(3*i+2)+2=27*i+20 by omega]
    rfl
  · let v := q/2
    have eq : q=2*v+1 := by unfold v;omega
    refine ⟨v,by omega,?_⟩
    rw [eq,fourOdd]
    unfold Forward2
    rw [show 9*(3*v+2)+2=27*v+20 by omega]
    rfl
private theorem powTwoNonzero (k : Nat) : (2:Nat)^k%3=1 ∨ (2:Nat)^k%3=2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with H|H <;> rw [H] <;> decide
-- No bound on the odd-run exponent: exact identification of the missing leaf.
theorem allEven (u : Nat) (he : u%2=0) (hm : u%3=1) :
    ∃ k d q i, 0<d ∧ d%2=1 ∧ d%3=0 ∧ u/2+1=2^k*d ∧
       3^k*d=2*q+1 ∧ q%3=1 ∧ 3^k*d≤12*(i+1) ∧ (Forward5 u ↔ Transfer i) := by
  let v := u/2
  have eu : u=2*v := by unfold v;omega
  have vm : v%3=2 := by omega
  obtain ⟨k,d,hd,od,eq⟩ := TailTerminalReverseTwoRouter.factor2 (v+1) (by omega)
  have m2 := powTwoNonzero k
  have dm : d%3=0 := by
    have H : (2^k*d)%3=0 := by rw [←eq];omega
    rw [Nat.mul_mod] at H
    rcases m2 with H1|H1 <;> rw [H1] at H <;> omega
  have m3 : (3^k*d)%3=0 := by rw [Nat.mul_mod,dm,Nat.mul_zero,Nat.zero_mod]
  have dp : (3^k*d)%2=1 := by
    rw [Nat.mul_mod,Nat.pow_mod,od]
    simp
  let q := (3^k*d)/2
  have eqQ : 3^k*d=2*q+1 := by unfold q;omega
  have qm : q%3=1 := by omega
  obtain ⟨i,hbound,hi⟩ := fourIndex q qm
  refine ⟨k,d,q,i,hd,od,dm,eq,eqQ,qm,by omega,?_⟩
  have vv : v=2^k*d-1 := by omega
  have E := oddRun k d hd
  rw [←vv,eqQ,show 2*q+1-1=2*q by omega] at E
  rw [eu,even5,E,half8]
  exact hi

theorem realEven (w : Nat) (he : w%2=0) :
    ∃ i, TailH200Common27Minus7V2.Port (TailH200Gap12FrontierV2.origin (8*w+1)) ↔ Transfer i := by
  let u := 7636+59049*w
  obtain ⟨k,d,q,i,_,_,_,_,_,_,_,H⟩ := allEven u (by unfold u;omega) (by unfold u;omega)
  have E := TailH200Gap12RouterV4.rowPort 1 w (by decide)
  change TailH200Common27Minus7V2.Port (TailH200Gap12FrontierV2.origin (8*w+1)) ↔
      (Converges (7636+59049*w) → Converges (22913+177147*w)) at E
  have eq : 22913+177147*w=3*u+5 := by unfold u;omega
  rw [eq] at E
  exact ⟨i,E.trans H⟩
end TailH200Gap12ForwardEvenV2
