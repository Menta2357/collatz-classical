import Mer498

namespace Mer499
open Mer498 Mer481

def Budget (d t r : Nat) := 32768*20^d*r ≤ t

theorem limits {d t r : Nat} (hr : 1≤r) (hb : Budget d t r) :
    128≤t ∧ 96*3^d≤t ∧ (margin d)^2*(4*r)≤t2 (margin d) t := by
  unfold Budget at hb
  have base : 32768*20^d ≤ t := Nat.le_trans (Nat.le_mul_of_pos_right _ hr) hb
  have pos := Nat.pow_pos (by decide : 0<20) (n:=d)
  have ht : 128≤t := by omega
  have small := Nat.pow_le_pow_left (by decide : 3≤20) d
  refine ⟨ht,by omega,?_⟩
  have lower2 := (lower (margin_ge d) (show 64≤t by omega)).1
  have scale : 2*((margin d)^2*(4*r)) ≤ t := by
    apply Nat.le_trans _ hb
    unfold margin
    rw [Nat.mul_pow,← Nat.pow_mul 3,Nat.mul_comm d 2,Nat.pow_mul 3 2]
    calc
      _ = 32768*(3^2)^d*r := by
        rw [show 32768=2*64^2*4 by decide]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by decide) _))
  omega

theorem down {d t r : Nat} (hr : 1≤r) (hb : Budget (d+1) t r) :
    Budget d (t3 (margin (d+1)) t) (8*r) := by
  have ht := (limits hr hb).1
  have g := (lower (margin_ge (d+1)) (show 64≤t by omega)).2.2 ht
  unfold Budget at hb ⊢
  rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_right_comm _ 20 r] at hb
  rw [← Nat.mul_assoc,Nat.mul_right_comm _ 8 r]
  omega

theorem uniform {d t h k r : Nat} (lo : t≤h) (hi : h≤k+5)
    (hr : 1≤r) (hb : Budget d t r) :
    2^r*(band (blocks d t) h).length ≤ 3*(k+7)^2*2^h := by
  induction d generalizing t h r with
  | zero =>
    have nil : (Mer480.orig h).filter (fun _ => false) = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (by simp)
    simp [blocks,band,nil]
  | succ d ih =>
    rw [blocks]
    apply Mer497.block _ (margin_ge _) lo hi (limits hr hb).2.2
    intro j lj hj
    exact ih lj hj (by omega) (down hr hb)

theorem seed (n : Nat) (hn : 38≤n) : Budget n (32^n) (32*n) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => unfold Budget; decide
  | succ d ih =>
    let n := 38+d
    have hn' : 38≤n := by unfold n; omega
    change Budget (n+1) (32^(n+1)) (32*(n+1))
    unfold Budget at ih ⊢
    rw [Nat.pow_succ,Nat.pow_succ 32,← Nat.mul_assoc]
    calc
      _ = 32768*20^n*32*(20*(n+1)) := by ac_rfl
      _ ≤ 32768*20^n*32*(32*n) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = 32768*20^n*(32*n)*32 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (ih hn')

end Mer499
