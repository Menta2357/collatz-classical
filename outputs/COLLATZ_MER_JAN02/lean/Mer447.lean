import Mer446

namespace Mer447
open Mer446
abbrev Word := List Bool

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

def total (n : Nat) (f : Word → Nat) := ((words n).map f).sum

theorem size (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

theorem member (w : Word) (n : Nat) : w ∈ words n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons h t => cases h <;> simp [words,ih]

theorem unique (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    unfold List.Nodup at *
    rw [words,List.pairwise_append]
    have inj (v : Bool) : ((words n).map (v :: ·)).Pairwise (· ≠ ·) := by
      rw [List.pairwise_map]
      exact ih.imp (by intro a b h eq; exact h (List.cons.inj eq).2)
    refine ⟨inj false,inj true,?_⟩
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    simp

theorem branch (n : Nat) (f : Word → Nat) :
    total (n+1) f = total n (fun w => f (false::w)) + total n (fun w => f (true::w)) := by
  have app (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  simp [total,words,List.map_map,Function.comp_def,app]

theorem splitWord (n m : Nat) (f : Word → Nat) :
    total (n+m) f = total n (fun w => total m (fun v => f (w++v))) := by
  induction n generalizing f with
  | zero => simp [total,words]
  | succ n ih =>
    rw [Nat.succ_add,branch,branch n,ih,ih]
    rfl

theorem constTotal (n C : Nat) : total n (fun _ => C) = 2^n*C := by
  induction n with
  | zero => simp [total,words]
  | succ n ih => rw [branch,ih,Nat.pow_succ,Nat.mul_right_comm,Nat.mul_two]

def costs (c : Word → Nat) (L : Nat) : Nat → Word → List Nat
  | 0, _ => []
  | b+1, w => c (w.take L) :: costs c L b (w.drop L)

def alphabet (c : Word → Nat) (L : Nat) := (words L).map c

theorem core (c : Word → Nat) (L b s : Nat) (f : List Nat → Nat) :
    total (L*b+s) (fun w => f (costs c L b w)) =
      2^s*tally (alphabet c L) b f := by
  induction b generalizing f with
  | zero => simp only [Nat.mul_zero,Nat.zero_add,costs,tally,constTotal]
  | succ b ih =>
    rw [Nat.mul_succ,Nat.add_comm (L*b),Nat.add_assoc,splitWord,tally]
    unfold total alphabet
    rw [List.map_map]
    have aux (ws : List Word) (len : ∀ w ∈ ws, w.length=L) :
        (ws.map (fun w => total (L*b+s) (fun v => f (costs c L (b+1) (w++v))))).sum =
        2^s*(ws.map (fun w => tally (alphabet c L) b (fun cs => f (c w::cs)))).sum := by
      induction ws with
      | nil => simp
      | cons w ws iw =>
        have hw := len w (by simp)
        have eq (v : Word) : costs c L (b+1) (w++v) = c w :: costs c L b v := by
          rw [costs,← hw,List.take_left,List.drop_left]
        rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add,
          iw (fun v hv => len v (by simp [hv]))]
        simp only [eq]
        rw [ih (fun cs => f (c w::cs))]
    exact aux (words L) (fun w hw => (member w L).mp hw)

def countPhase (c : Word → Nat) (L b r H N : Nat) :=
  total N (fun w => if b*H ≤ (costs c L b (w.drop r)).sum then 1 else 0)

theorem factor (c : Word → Nat) (L b r s H : Nat) :
    countPhase c L b r H (r+(L*b+s)) = 2^(r+s)*tail (alphabet c L) b H := by
  unfold countPhase
  rw [splitWord,Nat.pow_add,Nat.mul_assoc,← constTotal]
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  have eq (v : Word) : (w++v).drop r = v := by
    rw [← (member w r).mp hw,List.drop_left]
  simp only [eq]
  exact core c L b s (fun cs => if b*H≤cs.sum then 1 else 0)

theorem phase48 (c : Word → Nat) (b r : Nat) (hr : r≤47) :
    countPhase c 48 b r 61 (48*b+47) = 2^47*tail (alphabet c 48) b 61 := by
  have h := factor c 48 b r (47-r) 61
  rw [Nat.add_sub_of_le hr,show r+(48*b+(47-r))=48*b+47 by omega] at h
  exact h

theorem concentration48 (c : Word → Nat) (b r : Nat) (hr : r≤47)
    (cap : ∀ w : Word, w.length=48 → c w≤3072)
    (avg : (alphabet c 48).sum≤60*2^48) :
    (2^19*(2^19+3072+61))^b*countPhase c 48 b r 61 (48*b+47) ≤
      ((2^19+3072)*(2^19+60))^b*2^(48*b+47) := by
  have len : (alphabet c 48).length=2^48 := by rw [alphabet,List.length_map,size]
  have h := concrete (alphabet c 48) (by
    intro a ha
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact cap w ((member w 48).mp hw)) (by rw [len]; exact avg) b
  rw [len,← Nat.pow_mul] at h
  rw [phase48 c b r hr,Nat.mul_left_comm,Nat.pow_add,Nat.mul_comm (2^(48*b)),Nat.mul_left_comm _ (2^47) (2^(48*b))]
  exact Nat.mul_le_mul_left _ h

end Mer447
