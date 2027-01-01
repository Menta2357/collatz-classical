import Mer498

namespace Mer506
open Mer498 TerrasClock

variable {M k h i : Nat}

theorem length (hm : 64≤M) (cap : h≤2*k) : 500*t3 M h ≤ 499*k := by
  have a := (Mer495.lengths hm h).2
  have b := (Mer495.lengths hm (Mer495.next M h)).2
  have c := (Mer495.lengths hm (Mer495.next M (Mer495.next M h))).2
  unfold t3 t2 t1
  omega

theorem errorBound {f : Nat} (hm : 24000≤M) (cap : h≤2*k)
    (g : M*(f+h) ≤ M*(h+t3 M h+6)+12*h) :
    1000*f ≤ 999*k+6000 := by
  have a := Nat.mul_le_mul_left M (length (by omega : 64≤M) cap)
  have b := Nat.mul_le_mul_right k hm
  rw [Nat.mul_left_comm M 500,Nat.mul_left_comm M 499] at a
  simp only [Nat.mul_add,Nat.mul_comm M 6] at g
  apply Nat.le_of_mul_le_mul_left _ (show 0<M by omega)
  rw [Nat.mul_add,Nat.mul_left_comm M 1000,Nat.mul_left_comm M 999,Nat.mul_comm M 6000]
  omega

theorem terminal (hm : 24000≤M) (hk : 10000≤k) (cap : h≤2*k)
    (pos : 0<i) (level : i.log2=h)
    (good : Mer497.triple M h (fun _ => false) i=false) :
    (orbit i (span M h)).log2 < k := by
  have g := (physical (by omega : 64≤M) pos (by omega : h≤i.log2) good).2.2.2.1
  rw [level] at g
  have := errorBound hm cap g
  omega

theorem later (hm : 24000≤M) (hk : 10000≤k) (cap : h≤2*k)
    (pos : 0<i) (level : i.log2=h) (first : Mer494.bad M h i=false)
    (miss : k≤(orbit i (span M h)).log2) :
    Mer494.bad M (t1 M h) (orbit i h)=true ∨
    Mer494.bad M (t2 M h) (orbit i (h+t1 M h))=true := by
  rw [orbit_add]
  cases b : Mer494.bad M (t1 M h) (orbit i h) with
  | true => exact Or.inl rfl
  | false =>
    cases c : Mer494.bad M (t2 M h) (orbit (orbit i h) (t1 M h)) with
    | true => exact Or.inr rfl
    | false =>
      apply False.elim
      apply Nat.not_lt_of_ge miss (terminal hm hk cap pos level _)
      simp only [Mer497.triple,Mer497.stage,Bool.or_eq_false_iff]
      exact ⟨first,b,c,True.intro⟩

end Mer506
