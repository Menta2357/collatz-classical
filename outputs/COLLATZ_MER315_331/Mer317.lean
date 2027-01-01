import Mer315
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.NormNum

namespace Mer317
open Mer315

def D (L : Nat) : Int := 3^L-1

def R (L : Nat) (C : Int) : Nat :=
  Nat.findGreatest (fun r => (2:Int)^r ∣ C ∧ (2:Int)^r ∣ D L) (2*L)

theorem bounds (L : Nat) (C : Int) : 0 ≤ R L C ∧ R L C ≤ 2*L :=
  ⟨Nat.zero_le _,Nat.findGreatest_le _⟩

theorem divides (L : Nat) (C : Int) :
    (2:Int)^R L C ∣ C ∧ (2:Int)^R L C ∣ D L := by
  by_cases z : R L C=0
  · rw [z]; simp
  · unfold R at *
    exact Nat.findGreatest_of_ne_zero rfl z

theorem strict {L : Nat} (h : 1≤L) (C : Int) : R L C < 2*L := by
  have pos : 0 < D L := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have small : D L < (2:Int)^(2*L) := by
    rw [pow_mul,show (2:Int)^2=4 by decide]
    have H : (3:Int)^L ≤ 4^L := pow_le_pow_left₀ (by decide) (by decide) L
    unfold D
    omega
  have B := Int.le_of_dvd pos (divides L C).2
  have U := (bounds L C).2
  by_contra! e
  rw [le_antisymm U e] at B
  omega

theorem descentBook {L : Nat} {C A B : Int} (h : 1≤L)
    (a : 2*A=C) (b : 2*B=3*C-D L) :
    R L A ≤ R L C ∧ R L B ≤ R L C ∧ R L A + R L B + 1 ≤ 2*R L C := by
  have ca := divides L A
  have cb := divides L B
  have cc := divides L C
  have left : R L A ≤ R L C := by
    apply Nat.le_findGreatest (bounds L A).2
    exact ⟨a ▸ dvd_mul_of_dvd_right ca.1 2,ca.2⟩
  have right : R L B ≤ R L C := by
    by_contra! e
    have d := pow_dvd_pow (2:Int) (show R L C+1 ≤ R L B by omega)
    have dB := dvd_trans d cb.1
    have dD := dvd_trans d cb.2
    have dC : (2:Int)^(R L C+1) ∣ 2*C := by
      rw [pow_succ']
      exact mul_dvd_mul_left 2 cc.1
    have lift : (2:Int)^(R L C+1) ∣ C := by
      have u := Int.dvd_sub (Int.dvd_add (dvd_mul_of_dvd_right dB 2) dD) dC
      rwa [show 2*B+D L-2*C=C by omega] at u
    exact (Nat.not_succ_le_self (R L C))
      (Nat.le_findGreatest (strict h C) ⟨lift,dD⟩ : R L C+1 ≤ R L C)
  refine ⟨left,right,?_⟩
  by_contra! e
  have dA := dvd_trans (pow_dvd_pow (2:Int) (show R L C ≤ R L A by omega)) ca.1
  have dB := dvd_trans (pow_dvd_pow (2:Int) (show R L C ≤ R L B by omega)) cb.1
  have lift : (2:Int)^(R L C+1) ∣ C := by
    rw [pow_succ']; conv_rhs => rw [←a]
    exact mul_dvd_mul_left 2 dA
  have dD : (2:Int)^(R L C+1) ∣ D L := by
    have d : (2:Int)^(R L C+1) ∣ 2*B := by
      rw [pow_succ']
      exact mul_dvd_mul_left 2 dB
    have u := Int.dvd_sub (dvd_mul_of_dvd_right lift 3) d
    rwa [show 3*C-2*B=D L by omega] at u
  exact (Nat.not_succ_le_self (R L C))
    (Nat.le_findGreatest (strict h C) ⟨lift,dD⟩ : R L C+1 ≤ R L C)

theorem descent {L : Nat} (h : 1≤L) (C : Int) (even : C%2=0) :
    R L (C/2)+R L ((3*C-D L)/2)+1 ≤ 2*R L C := by
  have O : (3:Int)^L%2=1 := by exact_mod_cast odd3 L
  apply (descentBook h (C:=C) (A:=C/2) (B:=(3*C-D L)/2) (by omega) ?_).2.2
  unfold D
  omega

def childGap (H M L p b : Nat) := gap (next H (p+L) b) (next M p b) L

theorem physicalBook (H M L p b : Nat) (hb : b<2) (even : gap H M L%2=0) :
    bit H (p+L) b=bit M p b ∧
    2*childGap H M L p b =
      3^bit M p b * gap H M L + (bit M p b:Int) - 3^L * (bit M p b:Int) := by
  have U : bit H (p+L) b<2 := Nat.mod_lt _ (by decide)
  have V : bit M p b<2 := Nat.mod_lt _ (by decide)
  have pair := (fair H M L p _ _ U V).mp
    ⟨b,⟨hb,rfl,rfl⟩,by
      rintro j ⟨hj,_,hv⟩
      simp only [parity] at hv
      omega⟩
  have same : bit H (p+L) b=bit M p b := by omega
  refine ⟨same,?_⟩
  have tr := transition H M L p b
  dsimp only at tr
  rw [same,Nat.add_sub_cancel] at tr
  exact tr.elim (fun t => t.2.2) (fun f => by omega)

theorem physicalDescent (H M L p : Nat) (h : 1≤L) (even : gap H M L%2=0) :
    R L (childGap H M L p 0) + R L (childGap H M L p 1) + 1 ≤ 2*R L (gap H M L) := by
  have a := (physicalBook H M L p 0 (by decide) even).2
  have b := (physicalBook H M L p 1 (by decide) even).2
  rcases halves M p with ⟨u,v⟩ | ⟨u,v⟩
  · rw [u] at a
    rw [v] at b
    simp at a b
    exact (descentBook h a (B:=childGap H M L p 1) (by unfold D; omega)).2.2
  · rw [u] at a
    rw [v] at b
    simp at a b
    rw [Nat.add_comm (R L (childGap H M L p 0))]
    exact (descentBook h b (B:=childGap H M L p 0) (by unfold D; omega)).2.2
end Mer317
