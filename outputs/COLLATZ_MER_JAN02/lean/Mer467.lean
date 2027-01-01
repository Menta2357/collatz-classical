import Mer466

namespace Mer467
open Mer465 Mer466 Mer422

def up (q : Nat) := (65*q+40)/41

theorem budget (n δ : Nat) (hn : 321551≤n) (hd : δ≤47) :
    up (Q n)+(6*n+24)/25+(n+δ)/625 ≤ n+4*(u n/11) := by
  unfold up Q u
  omega

theorem ternary (q : Nat) : 3^q ≤ 2^up q := by
  have h : (3^q)^41 ≤ (2^up q)^41 := by
    rw [← Nat.pow_mul,Nat.mul_comm q,Nat.pow_mul,← Nat.pow_mul 2]
    calc
      _ ≤ (2^65)^q := Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := by
        rw [← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by unfold up; omega)
  exact Nat.le_of_not_gt (fun g => Nat.not_lt_of_ge h (Nat.pow_lt_pow_left g (by decide)))

theorem groups (v : Nat) : 2^(4*(v/11))*65536^v ≤ 84375^v := by
  let a := v/11
  let r := v%11
  have hv : v=11*a+r := by unfold a r; omega
  change 2^(4*a)*65536^v ≤ _
  rw [hv,Nat.pow_add,Nat.pow_add 84375,← Nat.mul_assoc,Nat.pow_mul,
      Nat.pow_mul 65536,Nat.pow_mul 84375,← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

theorem saving (n δ : Nat) (hn : 321551≤n) (hd : δ≤47) :
    3^Q n*2^((6*n+24)/25+(n+δ)/625)*65536^u n ≤ 2^n*84375^u n := by
  have h := budget n δ hn hd
  rw [Nat.add_assoc] at h
  calc
    _ ≤ 2^up (Q n)*2^((6*n+24)/25+(n+δ)/625)*65536^u n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (ternary _))
    _ ≤ 2^(n+4*(u n/11))*65536^u n := by
      rw [← Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
    _ ≤ _ := by
      rw [Nat.pow_add,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (groups _)

theorem tail (n δ : Nat) (hn : 321551≤n) (hd : δ≤47) :
    56*2^δ*3^Q n*65536^u n*Mer462.limit n ≤
      84375^u n*(56*2^(n+δ-(n+δ)/625)) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^((n+δ)/625) from Nat.pow_pos (by decide))
  have eq : n+δ-(n+δ)/625+(n+δ)/625=n+δ := by omega
  unfold Mer462.limit
  calc
    _ = 56*2^δ*(3^Q n*2^((6*n+24)/25+(n+δ)/625)*65536^u n) := by
      rw [Nat.pow_add]; ac_rfl
    _ ≤ 56*2^δ*(2^n*84375^u n) := Nat.mul_le_mul_left _ (saving n δ hn hd)
    _ = _ := by
      rw [Nat.mul_assoc (84375^u n),Nat.mul_assoc 56 (2^(n+δ-(n+δ)/625)),
        ← Nat.pow_add,eq,Nat.pow_add]
      ac_rfl

def Bound (b δ D c : Nat) : Prop :=
  let n := 48*b+47
  let k := n+δ
  276520501248^b*count (2^k) (fun j => event n (D*(2^k+j)+c)) ≤
    48*276520161280^b*2^k + 276520501248^b*(56*2^(k-k/625))

theorem reduce (b δ D c : Nat) (hb : 6698≤b) (hd : δ≤47)
    (h : Mer466.Bound b δ D c) : Mer467.Bound b δ D c := by
  let n := 48*b+47
  unfold Mer467.Bound
  dsimp only
  apply Nat.le_of_mul_le_mul_left _ (show 0<84375^u n from Nat.pow_pos (by decide))
  apply Nat.le_trans h
  rw [Nat.mul_add]
  apply Nat.add_le_add_left
  rw [Nat.mul_left_comm (84375^u n)]
  exact Nat.mul_le_mul_left _ (tail n δ (by unfold n; omega) hd)

theorem arms (b δ : Nat) (hb : 6698≤b) (hd : δ≤47) :
    Mer467.Bound b δ 3 2 ∧ Mer467.Bound b δ 27 20 :=
  ⟨reduce b δ 3 2 hb hd (Mer466.arms b δ hb).1,
   reduce b δ 27 20 hb hd (Mer466.arms b δ hb).2⟩

end Mer467
