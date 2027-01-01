import Mer465

namespace Mer466
open TerrasClock Mer422 Mer465

def u (n : Nat) := 79*n/800

def event (n z : Nat) : Bool :=
  decide (499*n ≤ 1000*oddCount z n ∧ 1000*oddCount z n ≤ 501*n ∧
    5*u n ≤ oddCount (orbit z n) (8*u n))

theorem size (n δ : Nat) (hn : 500 ≤ n) :
    H n δ + 2^(8*u n) ≤ 56*2^δ*3^Q n := by
  have ht := clock (q := Q n) (n := n) (by unfold Q; omega)
  change 2^(8*u n) ≤ 3^Q n at ht
  have e := Nat.mul_le_mul (show 1 ≤ 2^δ from Nat.pow_pos (by decide)) ht
  rw [Nat.one_mul] at e
  unfold H
  rw [Nat.mul_assoc, Nat.mul_assoc 56]
  omega

theorem mono (N : Nat) (P R : Nat → Bool)
    (sub : ∀ i, i<N → P i=true → R i=true) : count N P ≤ count N R := by
  rw [asTotal,asTotal]
  induction N with
  | zero => exact Nat.le_refl _
  | succ N ih =>
    rw [Mer422.succ,Mer422.succ]
    apply Nat.add_le_add (ih (fun i hi => sub i (by omega)))
    by_cases h : P N=true
    · simp [h,sub N (by omega) h]
    · simp [h]

def Bound (b δ D c : Nat) : Prop :=
  let n := 48*b+47
  let k := n+δ
  84375^(u n)*(276520501248^b*count (2^k)
    (fun j => event n (D*(2^k+j)+c))) ≤
    84375^(u n)*(48*276520161280^b*2^k) +
    276520501248^b*(56*2^δ*3^Q n*65536^(u n)*Mer462.limit n)

theorem bound (b δ D c : Nat) (hb : 6698≤b)
    (arm : (D=3 ∧ c=2) ∨ (D=27 ∧ c=20)) : Bound b δ D c := by
  unfold Bound
  intro n k
  have od : D%2=1 := by omega
  have sub : count (2^k) (fun j => event n (D*(2^k+j)+c)) ≤
      count (2^k) (Mer462.land n (D*2^k+c) D (Mer464.E (u n) (H n δ))) := by
    apply mono
    intro j hj hit
    unfold event at hit
    obtain ⟨lo,hi,next⟩ := of_decide_eq_true hit
    have low : 2^(n+δ) ≤ 2^k+j := Nat.le_add_right ..
    have high : 2^k+j < 2^(n+δ+1) := by
      rw [Nat.pow_succ]
      change 2^k+j < 2^k*2
      omega
    have tgt := band low high (z := D*(2^k+j)+c)
      (by rcases arm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp) lo hi
    unfold Mer462.land
    apply decide_eq_true
    rw [Nat.add_right_comm (D*2^k),← Nat.mul_add]
    exact (Mer464.member ..).mpr ⟨tgt.2.1,next⟩
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sub))
  apply Nat.le_trans (Mer464.transport (u n) (H n δ) b k (D*2^k+c) D hb
    (Nat.le_add_right n δ) od)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (size n δ (by unfold n; omega))))) _

theorem arms (b δ : Nat) (hb : 6698≤b) : Bound b δ 3 2 ∧ Bound b δ 27 20 :=
  ⟨bound b δ 3 2 hb (by decide),bound b δ 27 20 hb (by decide)⟩

end Mer466
