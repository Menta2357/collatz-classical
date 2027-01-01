import Mer484
namespace Mer485
open TerrasClock Mer481 Mer482 Mer483 Mer484

def V (k : Nat) := k+7
def J (k a : Nat) := List.range' a (k+6-a)
def F2 (k : Nat) := stage (second k) (bad (third k))
def F1 (k : Nat) := stage k (F2 k)

theorem mem (k a j : Nat) : j ∈ J k a ↔ a≤j ∧ j≤k+5 := by
  rw [J,List.mem_range'_1]
  omega

theorem size (k a : Nat) : (J k a).length ≤ V k := by
  simp only [J,List.length_range',V]
  omega

theorem reach {k h t a : Nat} (lo : t≤h) (hi : h≤k+5)
    (margin : 1000*a≤780*t) : Reach h t (J k a) := by
  intro x l r good
  obtain ⟨pos,g⟩ := geometry l r lo good
  unfold Geo at g
  exact ⟨pos,(mem ..).mpr (by omega)⟩

theorem middle {k h b : Nat} (hk : 1000≤k) (budget : 350000*(64*b)≤third k)
    (lo : second k≤h) (hi : h≤k+5) :
    2^(32*b)*(band (F2 k) h).length ≤ 3*V k*2^h := by
  have cmp : third k ≤ second k := by unfold third second; omega
  have low : 1000*third k ≤ 780*second k := by unfold third second; omega
  have cap : second k+2 ≤ V k := by unfold second V; omega
  apply Nat.le_trans (Mer484.iterate h (second k) (32*b) 1 (V k) (J k (third k))
    (bad (third k)) lo (by omega) (by decide) cap (size ..) (reach lo hi low) _)
  · simp
  intro j hj
  have h3 := (mem ..).mp hj
  rw [show 2*(32*b)=64*b by omega]
  exact Nat.le_trans (dyadic j (third k) (64*b) h3.1 (by omega))
    (Nat.mul_le_mul_right _ (by decide))

theorem start {k h b : Nat} (hk : 1000≤k) (budget : 350000*(64*b)≤third k)
    (lo : k≤h) (hi : h≤k+5) :
    2^(16*b)*(band (F1 k) h).length ≤ 3*(V k)^2*2^h := by
  have cmp : third k≤k := by unfold third; omega
  have low : 1000*second k≤780*k := by unfold second; omega
  rw [Nat.pow_two (V k)]
  apply Mer484.iterate h k (16*b) (V k) (V k) (J k (second k)) (F2 k)
    lo (by omega) (by unfold V; omega) (by unfold V; omega) (size ..) (reach lo hi low)
  intro j hj
  have a := (mem ..).mp hj
  rw [show 2*(16*b)=32*b by omega]
  exact middle hk budget a.1 a.2

theorem budget (k : Nat) : 350000*(64*Mer471.v k)≤third k := by
  unfold Mer471.v third
  omega

theorem octave {k h : Nat} (hk : 1000≤k) (lo : k≤h) (hi : h≤k+5) :
    2^(16*Mer471.v k)*(band (F1 k) h).length ≤ 3*(V k)^2*2^h :=
  start hk (budget k) lo hi

def time (k : Nat) := k+second k+third k
def failAt (k x : Nat) := decide (2^(57*k/100) ≤ orbit x (time k))

theorem physical {k h : Nat} (hk : 1000≤k) (lo : k≤h) (hi : h≤k+5) :
    100*time k≤231*k ∧
    2^(16*Mer471.v k)*(band (failAt k) h).length ≤ 3*(V k)^2*2^h := by
  refine ⟨by unfold time second third; omega,?_⟩
  apply Nat.le_trans _ (octave hk lo hi)
  apply Nat.mul_le_mul_left
  rw [Mer482.length,Mer482.length]
  apply Mer466.mono
  intro j hj hit
  have pos : 0<2^h+j := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (Nat.le_add_right ..)
  have level := Mer472.level h j hj
  cases e : F1 k (2^h+j) with
  | true => rfl
  | false =>
    simp only [F1,F2,stage,Bool.or_eq_false_iff] at e
    have goal := Mer483.terminal hk pos (by omega) (by omega) e.1 e.2.1 e.2.2
    exact False.elim (Nat.not_lt_of_ge (of_decide_eq_true hit) goal.2)

end Mer485
