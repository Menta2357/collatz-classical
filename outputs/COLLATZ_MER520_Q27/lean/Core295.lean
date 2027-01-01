import Clock63

namespace Mer295
open TerrasClock (orbit oddCount)
open Mer273.Rest (F Lift Fshift affine)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1500

def t0 : Nat := 394700284677140281189792499104358927829096069435295158198911
def s0 : Nat := 31414770824511806233429927702680451916495499566413062679709048864419362448423308560188059541201097631954198624449383845187767088804891412142277335575100090237879958040270849020104357832763558320
def t (n : Nat) := t0+2^198*n
def s (n : Nat) := s0+2^180*(3^292*n)
def Q (z : Nat) := 212302+2^18*z
def V (z : Nat) := 15941+3^9*z
def aux (z : Nat) := 5313+6561*z
def b (n : Nat) := aux (s n)
def t197 (k : Nat) := t0+2^197*k
def s197 (k : Nat) := s0+2^179*(3^292*k)
def b197 (k : Nat) := aux (s197 k)

theorem base :
    t0<2^198 ∧ 2^197≤t0 ∧ t0%2^29=392651391 ∧
    2^580≤aux s0 ∧ (9*aux s0+7)%2^180=0 ∧ (9*aux s0+7)%2^181=2^180 := by
  decide +kernel

theorem phases (n : Nat) :
    t n%2^29=392651391 ∧ t n%4096=639 ∧ s n%2048=432 ∧
    b n%2048=1137 ∧ b n%81=48 ∧ V (s n)%81=65 := by
  have ht : t n%2^29=392651391 := by
    unfold t
    rw [show (2:Nat)^198=2^29*2^169 by decide +kernel,Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
    exact base.2.2.1
  have hs : s n%2048=432 := by
    unfold s
    rw [show (2:Nat)^180=2048*2^169 by decide +kernel,Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
    decide +kernel
  refine ⟨ht,by omega,hs,?_⟩
  unfold b aux V
  omega

theorem bLine (n : Nat) : b n=aux s0+2^180*(3^300*n) := by
  unfold b aux s
  rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm 6561 (2^180),
    ←Nat.mul_assoc 6561 (3^292),show 6561*3^292=3^300 by decide +kernel]

theorem facts (n : Nat) :
    2^580≤b n ∧ 2^180 ∣ 9*b n+7 ∧ b n%27=21 := by
  have ph := (phases n).2.2.2.2.1
  refine ⟨?_,?_,by omega⟩
  · rw [bLine]
    exact Nat.le_trans base.2.2.2.1 (Nat.le_add_right _ _)
  · rw [bLine,Nat.mul_add,Nat.add_right_comm,Nat.mul_left_comm 9 (2^180)]
    exact Nat.dvd_add (Nat.dvd_of_mod_eq_zero base.2.2.2.2.1) (Nat.dvd_mul_right _ _)

theorem branch (n : Nat) : t197 (2*n)=t n ∧ s197 (2*n)=s n ∧ b197 (2*n)=b n := by
  have es : s197 (2*n)=s n := by
    unfold s197 s
    rw [Nat.mul_left_comm (3^292) 2,←Nat.mul_assoc (2^179),←Nat.pow_succ]
  refine ⟨?_,es,congrArg aux es⟩
  unfold t197 t
  rw [←Nat.mul_assoc,←Nat.pow_succ]

theorem mutantMod (k : Nat) : (9*b197 k+7)%2^180=2^179*(k%2) := by
  have eq : 9*b197 k+7=(9*aux s0+7)+2^179*(3^302*k) := by
    have e : b197 k=aux s0+2^179*(3^300*k) := by
      unfold b197 aux s197
      rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm 6561 (2^179),
        ←Nat.mul_assoc 6561 (3^292),show 6561*3^292=3^300 by decide +kernel]
    rw [e,Nat.mul_add,Nat.add_right_comm,Nat.mul_left_comm 9 (2^179),
      ←Nat.mul_assoc 9 (3^300),show 9*3^300=3^302 by decide +kernel]
  rw [eq,Nat.add_mod,base.2.2.2.2.1,Nat.zero_add,Nat.mod_mod,
      show (2:Nat)^180=2^179*2 by decide +kernel,Nat.mul_mod_mul_left,
      Nat.mul_mod (3^302) k,show (3:Nat)^302%2=1 by decide +kernel,
      Nat.one_mul,Nat.mod_mod]

theorem mutantTest (k : Nat) : 2^180 ∣ 9*b197 k+7 ↔ k%2=0 := by
  rw [Nat.dvd_iff_mod_eq_zero,mutantMod]
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0<(2:Nat)^179)
      (h.trans (Nat.mul_zero _).symm)
  · intro h
    rw [h,Nat.mul_zero]

theorem trace18 :
    orbit 212302 18=15941 ∧ oddCount 212302 18=9 ∧
    orbit (F 212302) 18=F 15941 ∧ oddCount (F 212302) 18=9 := by
  decide +kernel

theorem returns (lift : Lift) (z : Nat) :
    orbit (Q z) 18=V z ∧ orbit (F (Q z)) 18=F (V z) := by
  unfold Q V
  rw [Fshift,lift,lift,trace18.1,trace18.2.1,trace18.2.2.1,trace18.2.2.2]
  unfold F
  constructor <;> omega

-- Antes del paso 18 los términos constantes y las pendientes dan el mismo signo.
def gap (d : Nat) : Bool := decide (
  (orbit (F 212302) d < F (orbit 212302 d) ∧
   3^oddCount (F 212302) d ≤ 3^oddCount 212302 d) ∨
  (F (orbit 212302 d) < orbit (F 212302) d ∧
   3^oddCount 212302 d ≤ 3^oddCount (F 212302) d))

theorem primitive (lift : Lift) (z d : Nat) (lo : 0<d) (hi : d<18) :
    orbit (F (Q z)) d≠F (orbit (Q z) d) := by
  have table : (List.range 18).all (fun k => k==0 || gap k)=true := by decide +kernel
  have step := List.all_eq_true.mp table d (List.mem_range.mpr hi)
  have g : gap d=true := by simpa [Nat.ne_of_gt lo] using step
  rw [gap,decide_eq_true_eq] at g
  have bound : d≤18 := Nat.le_of_lt hi
  unfold Q
  rw [Fshift,affine lift _ _ _ _ bound,affine lift _ _ _ _ bound,Fshift,
      Nat.mul_left_comm 9 (3^oddCount 212302 d)]
  rcases g with ⟨lt,le⟩|⟨lt,le⟩
  · exact Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le lt
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)))
  · exact Nat.ne_of_gt (Nat.add_lt_add_of_lt_of_le lt
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)))

theorem guardOff (lift : Lift) (z m : Nat) :
    orbit (F (Q z)) 2≠2^m := by
  cases z with
  | zero =>
    have e : orbit (F (Q 0)) 2=18928+2^16*7 := by decide +kernel
    rw [e]
    exact Mer273.Rest.noPow (by decide) (by decide) m
  | succ z =>
    exact Mer273.Rest.nonPower lift (by decide : 2≤18)
      (by decide +kernel : orbit (F 212302) 2%2^(18-2)≠0) (Nat.succ_pos z) m

theorem target (z : Nat) : V z=3*aux z+2 ∧ F (V z)=27*aux z+20 := by
  unfold V F aux
  constructor <;> omega

theorem small (a z : Nat) (e : 9*a+7=2^399*Q z) :
    4096*(2*aux z+1)<729*(2*a+1) := by
  have p := Nat.mul_le_mul_right (Q z) (by decide : 64≤(2:Nat)^399)
  rw [←e] at p
  clear e
  unfold Q aux at *
  omega

end Mer295
