import Mer453

namespace Mer454
open Mer447 Mer453

def finalSum (B k t : Nat) (d : Bool) :=
  total t (fun w => B^e k (w++[d]))

theorem room {B a : Nat} (wide : a+1<B) (m : Nat) :
    a*B^m < B^(m+1)-1 := by
  have pos : 0<B^m := Nat.pow_pos (by omega)
  have h := Nat.mul_le_mul_right (B^m) (show a+2≤B by omega)
  rw [Nat.add_mul] at h
  rw [Nat.pow_succ,Nat.mul_comm (B^m)]
  omega

theorem packed {B t : Nat} (wide : 2^t+1<B) (m : Nat) (g : Word → Nat)
    (cap : ∀ w, g w≤m) :
    total t (fun w => B^g w) ≤ 2^t*B^m ∧ 2^t*B^m < B^(m+1)-1 := by
  refine ⟨?_,room wide m⟩
  rw [← size t]
  unfold total
  generalize words t = ws
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (_*B^m)]
    exact Nat.add_le_add (Nat.pow_le_pow_right (Nat.lt_trans (Nat.zero_lt_succ _) wide) (cap w)) ih

set_option exponentiation.threshold 6561 in
theorem fits {B t : Nat} (wide : 2^t+1<B) (g : Word → Nat) (cap : ∀ w, g w<6561) :
    total t (fun w => B^g w) ≤ 2^t*B^6560 ∧ 2^t*B^6560 < N B := by
  unfold N
  exact packed wide 6560 g (fun w => Nat.le_of_lt_succ (cap w))

theorem bound {B t : Nat} (wide : 2^t+1<B) (k : Nat) :
    S B k t ≤ 2^t*B^6560 ∧ 2^t*B^6560 < N B :=
  fits wide (e k) (fun _ => Nat.mod_lt _ (by decide))

theorem finalBound {B t : Nat} (wide : 2^t+1<B) (k : Nat) (d : Bool) :
    finalSum B k t d ≤ 2^t*B^6560 ∧ 2^t*B^6560 < N B :=
  fits wide (fun w => e k (w++[d])) (fun _ => Nat.mod_lt _ (by decide))

theorem exactRec {B k t : Nat} (wide : 2^(t+1)+1<B) (hk : k+1≤8) :
    S B (k+1) (t+1) = (S B (k+1) t+B^h k t*S B k t)%N B := by
  obtain ⟨lo,hi⟩ := bound wide (k+1)
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt lo hi)).symm.trans
    (recurrence (Nat.lt_trans (Nat.zero_lt_succ _) wide) hk t)

theorem finalFalse (B k t : Nat) : finalSum B k t false = S B k t := by
  simp only [finalSum,S,even]

theorem finalTrue {B k t : Nat} (wide : 2^t+1<B) (hk : k+1≤8) :
    finalSum B (k+1) t true = (B^h k t*S B k t)%N B := by
  obtain ⟨lo,hi⟩ := finalBound wide (k+1) true
  rw [← Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt lo hi)]
  have aux (ws : List Word) (len : ∀ w ∈ ws, w.length=t) :
      (ws.map (fun w => B^e (k+1) (w++[true]))).sum % N B =
      (B^h k t*(ws.map (fun w => B^e k w)).sum) % N B := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      have hd := Mer453.mono (B:=B) (Nat.lt_trans (Nat.zero_lt_succ _) wide) hk w (len w (by simp))
      have tail := ih (fun v hv => len v (by simp [hv]))
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add,
        Nat.add_mod,hd,tail,← Nat.add_mod]
  exact aux (words t) (fun w hw => (member w t).mp hw)

def U0 (B : Nat) := S B 8 47
def U1 (B : Nat) := (B^779*S B 7 47)%N B

set_option exponentiation.threshold 779 in
theorem byBit {B : Nat} (wide : 2^48+1<B) :
    finalSum B 8 47 false = U0 B ∧ finalSum B 8 47 true = U1 B := by
  refine ⟨finalFalse _ _ _,?_⟩
  have result := finalTrue (B:=B) (k:=7) (t:=47) (by omega) (by decide)
  rw [show h 7 47=779 by decide] at result
  exact result

end Mer454
