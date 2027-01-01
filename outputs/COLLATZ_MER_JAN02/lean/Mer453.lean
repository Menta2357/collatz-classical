import Mer449

namespace Mer453
open Mer447 Mer449

def N (B : Nat) := B^6561-1
def e (k : Nat) (w : Word) := 3^(8-k)*(readWord w).A % 6561
def h (k t : Nat) := 3^(8-(k+1))*2^t % 6561
def S (B k t : Nat) := total t (fun w => B^e k w)

theorem clock (w : Word) : (readWord w).t=w.length := by
  have aux (v : Word) (p : Book) : (v.foldl push p).t=p.t+v.length := by
    induction v generalizing p with
    | nil => simp
    | cons d v ih => rw [List.foldl_cons,ih,List.length_cons]; simp [push]; omega
  simp [readWord,aux]

theorem even (k : Nat) (w : Word) : e k (w++[false]) = e k w := by
  simp [e,readWord,List.foldl_append,push]

theorem odd {k t : Nat} (hk : k+1≤8) (w : Word) (len : w.length=t) :
    e (k+1) (w++[true]) = (e k w + h k t)%6561 := by
  have a : (readWord (w++[true])).A = 3*(readWord w).A+2^t := by
    rw [← len,← clock w]
    simp [readWord,List.foldl_append,push]
  unfold e h
  rw [a,Nat.mul_add,← Nat.mul_assoc,← Nat.pow_succ,
    show (8-(k+1)).succ=8-k by omega,← Nat.add_mod]

theorem cyclic {B : Nat} (pos : 0<B) (M r : Nat) :
    B^(r%M) % (B^M-1) = B^r % (B^M-1) := by
  have turn (u : Nat) : B^(u+M) % (B^M-1) = B^u % (B^M-1) := by
    have eq : B^M=1+(B^M-1) := by have := Nat.pow_pos (n:=M) pos; omega
    rw [Nat.pow_add]
    conv => lhs; lhs; rhs; rw [eq]
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul_mod_self_right]
  have loop (d : Nat) : B^(r%M+M*d) % (B^M-1) = B^(r%M) % (B^M-1) := by
    induction d with
    | zero => simp
    | succ d ih => rw [Nat.mul_succ,← Nat.add_assoc,turn,ih]
  have eq := loop (r/M)
  rw [Nat.mod_add_div] at eq
  exact eq.symm

theorem mono {B k t : Nat} (pos : 0<B) (hk : k+1≤8) (w : Word) (len : w.length=t) :
    B^e (k+1) (w++[true]) % N B = (B^h k t * B^e k w) % N B := by
  rw [odd hk w len, Nat.mul_comm,← Nat.pow_add]
  unfold N
  generalize 6561 = M
  exact cyclic pos M _

theorem recurrence {B k : Nat} (pos : 0<B) (hk : k+1≤8) (t : Nat) :
    S B (k+1) (t+1) % N B = (S B (k+1) t+B^h k t*S B k t) % N B := by
  let f := fun w : Word => B^e (k+1) w
  have last (w : Word) : total 1 (fun v => f (w++v)) = f w + f (w++[true]) := by
    simp [total,words,f,even]
  have aux (ws : List Word) (len : ∀ w ∈ ws, w.length=t) :
      (ws.map (fun w => total 1 (fun v => f (w++v)))).sum % N B =
      ((ws.map f).sum+B^h k t*(ws.map (fun w => B^e k w)).sum) % N B := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      have tail := ih (fun v hv => len v (by simp [hv]))
      have hd : f (w++[true])%N B = (B^h k t*B^e k w)%N B :=
        mono pos hk w (len w (by simp))
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      rw [last w]
      rw [Nat.add_add_add_comm (f w) (ws.map f).sum,
        Nat.add_mod (f w + f (w++[true])),tail,
        Nat.add_mod (f w) (f (w++[true])),hd,← Nat.add_mod (f w) (B^h k t*B^e k w),← Nat.add_mod]
  unfold S
  rw [splitWord t 1]
  exact aux (words t) (fun w hw => (member w t).mp hw)

theorem start (B k : Nat) : S B k 0 = 1 := by
  simp [S,total,words,e,readWord]

theorem zeroLevel (B t : Nat) : S B 0 t = 2^t := by
  have eq (w : Word) : e 0 w = 0 := by
    change 6561*(readWord w).A % 6561 = 0
    simp
  unfold S
  simp only [eq,Nat.pow_zero,constTotal,Nat.mul_one]

end Mer453
