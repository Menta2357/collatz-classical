import Core
import K2LocalHistory
namespace Debit
open K2LocalHistory R370ShortExchange
open scoped Classical
set_option maxHeartbeats 1500000
theorem pull {k x y : ℕ} (h : J x ≡ J y [MOD 2^(39+k)]) : x ≡ y [MOD 2^k] := by
  unfold J at h
  rw [pow_add] at h
  have t := Nat.ModEq.add_left_cancel' _ h
  rw [show (876488338465357824:ℕ)=2^39*3^13 by decide, mul_assoc,mul_assoc] at t
  exact Nat.ModEq.cancel_left_of_coprime (Nat.gcd_pow_left_of_gcd_eq_one (by decide : Nat.gcd 2 (3^13)=1))
    (Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ)^39≠0) t)

def tailP (a : Arm) (w : ℕ) := ∃ k, 18≤k ∧ Tower a k (J w)
theorem tailEq (a : Arm) (x y : ℕ) (u : tailP a x) (v : tailP a y) :
    x ≡ y [MOD 2^116] := by
  obtain ⟨k,hk,h,hx,_,ph,dh,_⟩ := u
  obtain ⟨l,hl,g,hy,_,pg,dg,_⟩ := v
  have f : F ((target a).at h) ≡ F ((target a).at g) [MOD 2^105] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_trans (pow_dvd_pow 2 (by omega : 105≤6*k-1)) dh)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_trans (pow_dvd_pow 2 (by omega : 105≤6*l-1)) dg)).symm
  have e := f.add_right 2
  unfold F at e
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at e
  have z := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd (2^105) 55=1) e
  change base a + stride a*h ≡ base a + stride a*g [MOD 2^105] at z
  have b := Nat.ModEq.cancel_left_of_coprime (by cases a <;> decide : Nat.gcd (2^105) (stride a)=1)
    (Nat.ModEq.add_left_cancel' _ z)
  apply pull
  rw [hx,hy]
  exact (b.mul_left' (2^50)).add_left (entry a)

def firstP (a : Arm) (m w : ℕ) := ∃ k, k≤m ∧ Tower a k (J w)
def fee : ℕ → ℚ
  | 0 => 0
  | m+1 => fee m + 1/2^(11+6*(m+1))
theorem firstFee (a : Arm) {n v : ℕ} (hn : 116≤n) (m : ℕ) (hm : m≤17) :
    C n v (firstP a m) ≤ (2:ℚ)^n * fee m := by
  induction m with
  | zero =>
    have no (x : ℕ) : ¬firstP a 0 x := by
      rintro ⟨k,h,_,_,p,_⟩
      omega
    simp [C,no,fee]
  | succ m ih =>
    rw [fee,mul_add,←mul_div_assoc,mul_one]
    apply cover (r:=fun w=>Tower a (m+1) (J w)) _ (ih (by omega))
    · apply atom (by omega)
      obtain ⟨_,_,cls⟩ := oneCylinder a (m+1) (by omega)
      intro x y hx hy
      apply pull
      rw [show 39+(11+6*(m+1))=50+6*(m+1) by omega]
      exact ((cls _).mp hx).trans ((cls _).mp hy).symm
    · rintro w ⟨k,h,hk⟩
      by_cases e : k=m+1
      · exact .inr (e ▸ hk)
      · exact .inl ⟨k,by omega,hk⟩
theorem armFee (a : Arm) {n v : ℕ} (hn : 116≤n) :
    C n v (fun w=>∃ k, Tower a k (J w)) ≤ (2:ℚ)^n * fee 17 + 2^n/2^116 := by
  apply cover _ (firstFee a hn 17 le_rfl) (atom hn (tailEq a))
  rintro w ⟨k,h⟩
  by_cases e : k≤17
  · exact .inl ⟨k,e,h⟩
  · exact .inr ⟨k,by omega,h⟩
def reserve (w : ℕ) := w%256≠32 ∧ w%256≠57 ∧ R370ReserveShiftedSeedActive.Cut (J w)
def loss : ℚ := 1325/2^25 + 9122727350349276121/2^71
def L : ℚ := 82102161930778144736528191597771758/2^116
theorem debit {n v : ℕ} (hn : 116≤n) (hr : C n v reserve ≤ (2:ℚ)^n*loss) :
    C n v (fun w=>veto (J w)) ≤ (2:ℚ)^n * (1-L) := by
  have r (c : ℕ) : C n v (fun w=>w%256=c) ≤ (2:ℚ)^n/2^8 :=
    atom (by omega) (fun _ _ h g => Eq.trans h (Eq.symm g))
  have s (c : ℕ) : C n v (fun w=>J w%2^64=c) ≤ (2:ℚ)^n/2^25 :=
    atom (by omega) (fun _ _ h g => pull (Eq.trans h (Eq.symm g)))
  have add := cover (n:=n) (v:=v) (p:=fun w=>veto (J w))
      (q:=fun w=>w%256=32 ∨ w%256=57) (r:=fun w=>reserve w ∨
        ((J w%2^64=12912848999676903301 ∨ J w%2^64=3689476962822127493) ∨
        (∃ k, Tower .left k (J w)) ∨ ∃ k, Tower .right k (J w)))
      (by
        intro w h
        by_cases e : w%256=32 ∨ w%256=57
        · exact .inl e
        right
        rcases h with t|t|⟨k,hk,h⟩|⟨a,k,h⟩
        · exact .inl ⟨fun x=>e (.inl x),fun x=>e (.inr x),t⟩
        · exact .inr (.inl (.inl t))
        · exact .inr (.inl (.inr (R370Direct64Tower.onSwap hk h)))
        · cases a
          · exact .inr (.inr (.inl ⟨k,h⟩))
          · exact .inr (.inr (.inr ⟨k,h⟩)))
      (cover (fun _ h=>h) (r 32) (r 57))
      (cover (fun _ h=>h) hr (cover (fun _ h=>h)
        (cover (fun _ h=>h) (s _) (s _))
        (cover (fun _ h=>h) (armFee .left hn) (armFee .right hn))))
  apply add.trans
  norm_num [fee,loss,L]
  linarith
end Debit
