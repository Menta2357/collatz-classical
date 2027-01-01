import HeightKernel267
import Power263
import TernaryOrder

namespace Height267
open Power263 (N ap x)
open Pivot259 (i j w)
open TerrasClock (orbit orbit_add oddCount)
open CollatzCharacterBridge.CoberturaInverted (X Y Converges converges_shift Transfer)
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option exponentiation.threshold 700

def B : Nat := (9*i N+7)/2^180
def b (h : Nat) := h-179
def r0 (h : Nat) := offset B (h-180)
def R (h t : Nat) := r0 h+2^(b h)*t
def n (h t : Nat) := ap (R h t)
def A (h t : Nat) := i (n h t)
def J (h t : Nat) := j (n h t)

theorem baseOdd : B%2=1 := by decide +kernel

theorem book (k : Nat) : 9*i (ap k)+7=2^180*(B+3^292*k) := by
  have base : 9*i N+7=2^180*B := by decide +kernel
  have line : i (ap k)=i N+2^180*3^290*k := by
    unfold i ap
    rw [Nat.mul_add (2048*3^286) N,←Nat.add_assoc,
      ←Nat.mul_assoc (2048*3^286) (81*2^169),
      show 2048*3^286*(81*2^169)=2^180*3^290 by decide +kernel]
  rw [line,Nat.mul_add 9,Nat.add_right_comm,base,Nat.mul_add (2^180),
      ←Nat.mul_assoc 9 (2^180*3^290) k,←Nat.mul_assoc (2^180) (3^292) k,
      show 9*(2^180*3^290)=2^180*3^292 by decide +kernel]

theorem r0Small {h : Nat} (high : 180≤h) : r0 h<2^(b h) := by
  rw [show b h=h-180+1 by unfold b;omega]
  exact (offsetSpec B (h-180)).1

/-- The selected residue is necessary and sufficient on the free parameter. -/
theorem selector {h : Nat} (high : 180≤h) (k : Nat) :
    Exact h (9*i (ap k)+7) ↔ k%2^(b h)=r0 h := by
  rw [book]
  have e := crt B (h-180) k
  rw [show 180+(h-180)=h by omega,show h-180+1=b h by unfold b;omega] at e
  exact e

theorem exactHeight {h : Nat} (high : 180≤h) (t : Nat) : Exact h (9*A h t+7) := by
  apply (selector high (R h t)).mpr
  unfold R
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (r0Small high)]

theorem distinctHeights {h k : Nat} (hh : 180≤h) (hk : 180≤k) (neq : h≠k)
    (t s : Nat) : A h t ≠ A k s := by
  intro hit
  have ht := exactHeight hh t
  rw [hit] at ht
  exact neq (exactUnique ht (exactHeight hk s))

theorem separate (h k t s : Nat) : J h t ≠ A k s := by
  intro hit
  have eq : J h t%81=A k s%81 := congrArg (fun z : Nat => z%81) hit
  have left : J h t%81=42 := (Power263.indexAP (R h t)).2.1
  have right : A k s%81=15 := (Power263.indexAP (R k s)).1
  rw [left,right] at eq
  exact (by decide : (42:Nat) ≠ 15) eq

def start (h : Nat) := x+3^184*r0 h
def y (h : Nat) := orbit (start h) (b h)
def o (h : Nat) := oddCount (start h) (b h)
def D (h : Nat) := 184+o h
def Guard (h t m : Nat) : Prop := 2^m=y h+3^(D h)*t

theorem unit (h : Nat) : y h%3 ≠ 0 := by
  apply unitOrbit (y:=start h)
  unfold start
  rw [show 3^184=3*3^183 by decide +kernel,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  decide +kernel

theorem cut (h t : Nat) :
    orbit (w (n h t)) (344+b h)=y h+3^(D h)*t := by
  have line : x+3^184*R h t=start h+2^(b h)*(3^184*t) := by
    unfold R start
    rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm (3^184) (2^(b h))]
  unfold n
  rw [orbit_add,Power263.prefix344,line,Power261.liftOrbit,←Nat.mul_assoc,←Nat.pow_add,
      Nat.add_comm (oddCount (start h) (b h)) 184]
  rfl

/-- The ternary shift comes from an existing lift of the order of 2. -/
theorem digit : Digit := by
  intro d u
  obtain ⟨v,pow,one⟩ := Incoming.lift3 d
  have dvd : 3 ∣ 3^(d+1) := Nat.pow_dvd_pow 3 (by omega : 1≤d+1)
  obtain ⟨z,pz,modz⟩ := Incoming.times3 dvd one (2*u)
  refine ⟨2*3^d*(2*u),z,?_,by omega⟩
  rw [Nat.pow_mul,pow,pz]

/-- At each height the selected power and the free parameter can both exceed any bound. -/
theorem unboundedGuard (h L : Nat) :
    ∃ m t : Nat, L<m ∧ L<t ∧ Guard h t m := by
  have eq : D h=183+o h+1 := by unfold D; rw [Nat.add_right_comm 183,show 183+1=184 by decide]
  unfold Guard
  rw [eq]
  exact powersFromDigit digit (unit h) (183+o h) L

theorem guardOfMod {h m : Nat} (large : y h ≤ 2^m)
    (res : 2^m%3^(D h)=y h%3^(D h)) :
    Guard h ((2^m-y h)/3^(D h)) m := by
  have dvd : 3^(D h) ∣ 2^m-y h := (Nat.modEq_iff_dvd' large).mp res.symm
  unfold Guard
  rw [Nat.mul_div_cancel' dvd,Nat.add_sub_of_le large]

theorem toOne {h t m : Nat} (g : Guard h t m) :
    orbit (w (n h t)) ((344+b h)+m)=1 := by
  have tail := (MCMinimum.pad 1 m).1
  rw [Nat.mul_one] at tail
  unfold Guard at g
  rw [orbit_add,cut,←g]
  exact tail

theorem directW {h t m : Nat} (g : Guard h t m) : Converges (w (n h t)) :=
  ⟨_,toOne g⟩

theorem xOne {h t m : Nat} (g : Guard h t m) :
    orbit (X (J h t)) (286+((344+b h)+m))=1 := by
  unfold J
  rw [orbit_add,Pivot259.xHit]
  exact toOne g

theorem viaJ {h t m : Nat} (g : Guard h t m) (atJ : Transfer (J h t)) :
    Converges (Y (A h t)) := by
  have cy := atJ ⟨_,xOne g⟩
  have hit := (converges_shift (Y (J h t)) 450).mpr cy
  rw [show orbit (Y (J h t)) 450=Y (A h t) from Pivot259.yHit (n h t)] at hit
  exact hit

theorem route {h t m : Nat} (g : Guard h t m) : Transfer (J h t) → Transfer (A h t) :=
  fun atJ _ => viaJ g atJ

theorem lower (h t : Nat) : t≤A h t := by
  have step (z c a : Nat) (hc : 0<c) : z≤a+c*z :=
    Nat.le_trans (Nat.le_mul_of_pos_left z hc) (Nat.le_add_left _ _)
  have st : t≤R h t := step t _ _ (Nat.pow_pos (by decide : 0<2))
  have sn : R h t≤n h t := step (R h t) _ _ (by decide : 0<81*2^169)
  have sa : n h t≤A h t := step (n h t) _ _ (by decide : 0<2048*3^286)
  exact Nat.le_trans st (Nat.le_trans sn sa)

/-- Infinitely many destinations at each exact height. No assumption of transfer is
    required for the hit from X(J) or the height. The last implication keeps J explicit. -/
theorem allHeights (h : Nat) (high : 180≤h) (L : Nat) :
    ∃ m t : Nat, L<m ∧ L<t ∧ L<A h t ∧ Guard h t m ∧ Exact h (9*A h t+7) ∧
      Converges (w (n h t)) ∧ Converges (X (J h t)) ∧
      (Transfer (J h t) → Transfer (A h t)) := by
  obtain ⟨m,t,hm,ht,g⟩ := unboundedGuard h L
  exact ⟨m,t,hm,ht,Nat.lt_of_lt_of_le ht (lower h t),g,exactHeight high t,
    directW g,⟨_,xOne g⟩,route g⟩

end Height267
