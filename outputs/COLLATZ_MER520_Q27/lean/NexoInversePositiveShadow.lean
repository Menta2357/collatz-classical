import Std
namespace NexoInversePositiveShadow
set_option maxHeartbeats 0
set_option maxRecDepth 8192
inductive Inv : Nat → Nat → Nat → Nat → Prop
  | nil (n : Nat) : Inv n n 0 0
  | even {n q p l : Nat} : Inv (2*n) q p l → Inv n q p (l+1)
  | odd {n k q p l : Nat} : 0<k → 3*k+1=2*n → Inv k q p l → Inv n q (p+1) (l+1)
theorem pos {n q p l : Nat} (H : Inv n q p l) (hn : 0<n) : 0<q := by
  induction H with
  | nil => exact hn
  | even H ih => exact ih (by omega)
  | odd hk eq H ih => exact ih hk
theorem slope {n q p l : Nat} (H : Inv n q p l) : 3^p*q≤2^l*n := by
  induction H with
  | nil => simp
  | even H ih =>
    rw [Nat.pow_succ]
    simpa [Nat.mul_assoc] using ih
  | @odd n k q p l hk eq H ih =>
    have A : 3*k≤2*n := by omega
    have B := Nat.mul_le_mul_left 3 ih
    have C := Nat.mul_le_mul_left (2^l) A
    rw [Nat.pow_succ,Nat.pow_succ]
    calc
      (3^p*3)*q=3*(3^p*q) := by ac_rfl
      _ ≤ 3*(2^l*k) := B
      _ = 2^l*(3*k) := by ac_rfl
      _ ≤ 2^l*(2*n) := C
      _ = (2^l*2)*n := by ac_rfl
theorem shadow {n q p l : Nat} (H : Inv n q p l) :
    ∀ (s m d : Nat), 0<s → n=s+3^m*d → p≤m →
      ∃ r, Inv s r p l ∧ q=r+3^(m-p)*2^l*d := by
  induction H with
  | nil n =>
    intro s m d hs E _
    exact ⟨s,Inv.nil s,by simpa using E⟩
  | @even n q p l H ih =>
    intro s m d hs E hp
    have EN : 2*n=2*s+3^m*(2*d) := by rw [E,Nat.mul_add]; ac_rfl
    obtain ⟨r,R,Q⟩ := ih (2*s) m (2*d) (by omega) EN hp
    exact ⟨r,Inv.even R,by rw [Q,Nat.pow_succ]; ac_rfl⟩
  | @odd n k q p l hk ee H ih =>
    intro s m d hs E hp
    have hm : 0<m := by omega
    let m' := m-1
    have Em : m=m'+1 := by dsimp [m']; omega
    have P : 3^m*d=3*(3^m'*d) := by rw [Em,Nat.pow_succ]; ac_rfl
    have N : n=s+3*(3^m'*d) := by omega
    have V : (2*s-1)%3=0 := by omega
    let k' := (2*s-1)/3
    have EK : 3*k'+1=2*s := by
      have DD := Nat.mod_add_div (2*s-1) 3
      rw [V,Nat.zero_add] at DD
      dsimp [k']; omega
    have PK : 0<k' := by omega
    have K : k=k'+3^m'*(2*d) := by
      have E2 : 3*(3^m'*(2*d))=2*(3*(3^m'*d)) := by ac_rfl
      omega
    obtain ⟨r,R,Q⟩ := ih k' m' (2*d) PK K (by dsimp [m']; omega)
    have EP : m' - p = m-(p+1) := by dsimp [m']; omega
    refine ⟨r,Inv.odd PK EK R,?_⟩
    rw [Q,EP,Nat.pow_succ]
    ac_rfl
theorem noCheap {n q p l m d : Nat} (H : Inv n q p l) (E : n=1+3^m*d) (hp : p≤m) :
    n≤q := by
  obtain ⟨r,R,Q⟩ := shadow H 1 m d (by decide) E hp
  have P := pos R (by decide)
  have SL := slope R
  rw [Nat.mul_one] at SL
  have SP : 3^p≤2^l := by
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ P) SL
  have Hm : 3^m=3^(m-p)*3^p := by
    rw [←Nat.pow_add,show m-p+p=m by omega]
  have C := Nat.mul_le_mul_right d (Nat.mul_le_mul_left (3^(m-p)) SP)
  rw [←Hm] at C
  omega
#print axioms shadow
#print axioms noCheap
end NexoInversePositiveShadow
