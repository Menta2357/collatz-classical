import Nexo701Certificates

namespace TernaryBridge
open Nexo701
def X (u : Nat) := 3*u+2
def Y (u : Nat) := 27*u+20
def U (h : Nat) := 74+2187*h
def V (h : Nat) := 1888+55296*h
def P (C : Nat → Prop) (u : Nat) := C (X u) → C (Y u)

-- The list records the input parities in chronological order.
def trace : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => trace k x ++ [run k x % 2]

private theorem X0 (h : Nat) : run 0 (X (V h)) = 5666+165888*h ∧ trace 0 (X (V h)) = [] := by
  refine ⟨?_, rfl⟩
  unfold run X V
  omega
private theorem X1 (h : Nat) : run 1 (X (V h)) = 2833+82944*h ∧ trace 1 (X (V h)) = [0] := by
  obtain ⟨hv, ht⟩ := X0 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (5666+165888*h) % 2 = 0 := by omega
    rw [hp]
    rfl
private theorem X2 (h : Nat) : run 2 (X (V h)) = 4250+124416*h ∧ trace 2 (X (V h)) = [0,1] := by
  obtain ⟨hv, ht⟩ := X1 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (2833+82944*h) % 2 = 1 := by omega
    rw [hp]
    rfl
private theorem X3 (h : Nat) : run 3 (X (V h)) = 2125+62208*h ∧ trace 3 (X (V h)) = [0,1,0] := by
  obtain ⟨hv, ht⟩ := X2 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (4250+124416*h) % 2 = 0 := by omega
    rw [hp]
    rfl
private theorem X4 (h : Nat) : run 4 (X (V h)) = 3188+93312*h ∧ trace 4 (X (V h)) = [0,1,0,1] := by
  obtain ⟨hv, ht⟩ := X3 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (2125+62208*h) % 2 = 1 := by omega
    rw [hp]
    rfl
private theorem X5 (h : Nat) : run 5 (X (V h)) = 1594+46656*h ∧ trace 5 (X (V h)) = [0,1,0,1,0] := by
  obtain ⟨hv, ht⟩ := X4 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (3188+93312*h) % 2 = 0 := by omega
    rw [hp]
    rfl
private theorem X6 (h : Nat) : run 6 (X (V h)) = 797+23328*h ∧ trace 6 (X (V h)) = [0,1,0,1,0,0] := by
  obtain ⟨hv, ht⟩ := X5 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (1594+46656*h) % 2 = 0 := by omega
    rw [hp]
    rfl
private theorem X7 (h : Nat) : run 7 (X (V h)) = 1196+34992*h ∧ trace 7 (X (V h)) = [0,1,0,1,0,0,1] := by
  obtain ⟨hv, ht⟩ := X6 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (797+23328*h) % 2 = 1 := by omega
    rw [hp]
    rfl
private theorem X8 (h : Nat) : run 8 (X (V h)) = 598+17496*h ∧ trace 8 (X (V h)) = [0,1,0,1,0,0,1,0] := by
  obtain ⟨hv, ht⟩ := X7 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (1196+34992*h) % 2 = 0 := by omega
    rw [hp]
    rfl
private theorem X9 (h : Nat) : run 9 (X (V h)) = 299+8748*h ∧ trace 9 (X (V h)) = [0,1,0,1,0,0,1,0,0] := by
  obtain ⟨hv, ht⟩ := X8 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (598+17496*h) % 2 = 0 := by omega
    rw [hp]
    rfl
private theorem X10 (h : Nat) : run 10 (X (V h)) = 449+13122*h ∧ trace 10 (X (V h)) = [0,1,0,1,0,0,1,0,0,1] := by
  obtain ⟨hv, ht⟩ := X9 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (299+8748*h) % 2 = 1 := by omega
    rw [hp]
    rfl
theorem X11 (h : Nat) : run 11 (X (V h)) = 674+19683*h ∧ trace 11 (X (V h)) = [0,1,0,1,0,0,1,0,0,1,1] := by
  obtain ⟨hv, ht⟩ := X10 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (449+13122*h) % 2 = 1 := by omega
    rw [hp]
    rfl
private theorem Y0 (h : Nat) : run 0 (Y (V h)) = 50996+1492992*h ∧ trace 0 (Y (V h)) = [] := by
  refine ⟨?_, rfl⟩
  unfold run Y V
  omega
private theorem Y1 (h : Nat) : run 1 (Y (V h)) = 25498+746496*h ∧ trace 1 (Y (V h)) = [0] := by
  obtain ⟨hv, ht⟩ := Y0 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (50996+1492992*h) % 2 = 0 := by omega
    rw [hp]
    rfl
private theorem Y2 (h : Nat) : run 2 (Y (V h)) = 12749+373248*h ∧ trace 2 (Y (V h)) = [0,0] := by
  obtain ⟨hv, ht⟩ := Y1 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (25498+746496*h) % 2 = 0 := by omega
    rw [hp]
    rfl
private theorem Y3 (h : Nat) : run 3 (Y (V h)) = 19124+559872*h ∧ trace 3 (Y (V h)) = [0,0,1] := by
  obtain ⟨hv, ht⟩ := Y2 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (12749+373248*h) % 2 = 1 := by omega
    rw [hp]
    rfl
private theorem Y4 (h : Nat) : run 4 (Y (V h)) = 9562+279936*h ∧ trace 4 (Y (V h)) = [0,0,1,0] := by
  obtain ⟨hv, ht⟩ := Y3 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (19124+559872*h) % 2 = 0 := by omega
    rw [hp]
    rfl
private theorem Y5 (h : Nat) : run 5 (Y (V h)) = 4781+139968*h ∧ trace 5 (Y (V h)) = [0,0,1,0,0] := by
  obtain ⟨hv, ht⟩ := Y4 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (9562+279936*h) % 2 = 0 := by omega
    rw [hp]
    rfl
private theorem Y6 (h : Nat) : run 6 (Y (V h)) = 7172+209952*h ∧ trace 6 (Y (V h)) = [0,0,1,0,0,1] := by
  obtain ⟨hv, ht⟩ := Y5 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (4781+139968*h) % 2 = 1 := by omega
    rw [hp]
    rfl
private theorem Y7 (h : Nat) : run 7 (Y (V h)) = 3586+104976*h ∧ trace 7 (Y (V h)) = [0,0,1,0,0,1,0] := by
  obtain ⟨hv, ht⟩ := Y6 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (7172+209952*h) % 2 = 0 := by omega
    rw [hp]
    rfl
private theorem Y8 (h : Nat) : run 8 (Y (V h)) = 1793+52488*h ∧ trace 8 (Y (V h)) = [0,0,1,0,0,1,0,0] := by
  obtain ⟨hv, ht⟩ := Y7 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (3586+104976*h) % 2 = 0 := by omega
    rw [hp]
    rfl
private theorem Y9 (h : Nat) : run 9 (Y (V h)) = 2690+78732*h ∧ trace 9 (Y (V h)) = [0,0,1,0,0,1,0,0,1] := by
  obtain ⟨hv, ht⟩ := Y8 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (1793+52488*h) % 2 = 1 := by omega
    rw [hp]
    rfl
private theorem Y10 (h : Nat) : run 10 (Y (V h)) = 1345+39366*h ∧ trace 10 (Y (V h)) = [0,0,1,0,0,1,0,0,1,0] := by
  obtain ⟨hv, ht⟩ := Y9 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (2690+78732*h) % 2 = 0 := by omega
    rw [hp]
    rfl
theorem Y11 (h : Nat) : run 11 (Y (V h)) = 2018+59049*h ∧ trace 11 (Y (V h)) = [0,0,1,0,0,1,0,0,1,0,1] := by
  obtain ⟨hv, ht⟩ := Y10 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [trace, ht, hv]
    have hp : (1345+39366*h) % 2 = 1 := by omega
    rw [hp]
    rfl
theorem bridge11 (h : Nat) : run 11 (X (V h)) = 9*U h+8 ∧
    run 11 (Y (V h)) = Y (U h) ∧ (V h+1)%3 = 2 := by
  rw [(X11 h).1, (Y11 h).1]
  unfold U V Y
  exact ⟨by omega, by omega, by omega⟩

section Transfer
variable {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n))

include stable in
private theorem along (k n : Nat) : C n ↔ C (run k n) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact ih.trans (stable _)

-- Each odd step consumes one factor of two from n+1.
include stable in
private theorem strip (r a : Nat) (ha : 0 < a) :
    C (2^r*a-1) ↔ C (3^r*a-1) := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    have pos : 0 < 2^r*a := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) ha
    have step : F (2^(r+1)*a-1) = 2^r*(3*a)-1 := by
      have lhs : 2^(r+1)*a = 2*(2^r*a) := by rw [Nat.pow_succ]; ac_rfl
      have rhs : 2^r*(3*a) = 3*(2^r*a) := by ac_rfl
      rw [lhs, rhs]
      unfold F
      split <;> omega
    apply (stable _).trans
    rw [step]
    simpa only [Nat.pow_succ, Nat.mul_assoc] using ih (3*a) (by omega)

theorem cuts (q : Nat) (hq : q%2=1) (ht : q%3=0) :
    let y := 3*q-1
    (y%4=2 ∧ run 2 y = run 2 (3*y+2)) ∨
    (y%4=0 ∧ ∃ w, w+1=(q+1)/4 ∧ (w+1)%3 ≠ 0 ∧
      run 2 y = X w ∧ run 2 (3*y+2) = Y w) := by
  dsimp only
  by_cases h : (3*q-1)%4=2
  · left
    refine ⟨h, ?_⟩
    simp only [run, F]
    split <;> split <;> split <;> split <;> omega
  · right
    refine ⟨by omega, (q+1)/4-1, by omega, by omega, ?_, ?_⟩ <;>
      simp only [run, F, X, Y] <;> split <;> split <;> omega

include stable in
theorem transfer (h r d : Nat) (factor : U h + 1 = 2^r*d) (odd : d%2=1) :
    P C (V h) →
    (∀ w, (3*(3^r*d)-1)%4=0 → w+1=(3^r*d+1)/4 → (w+1)%3≠0 → P C w) →
    P C (U h) := by
  intro pv pw hx
  let q := 3^r*d
  have hq : q%2=1 := by
    dsimp [q]
    rw [Nat.mul_mod, Nat.pow_mod, odd]
    simp
  have ht : q%3=0 := by
    cases r with
    | zero =>
      simp [q]
      simp [U] at factor
      omega
    | succ r =>
      simp [q, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_mod]
  have hd : 0 < d := by omega
  have form (k : Nat) : k*(U h+1) = 2^r*(k*d) := by
    rw [factor]
    ac_rfl
  have sx : C (X (U h)) ↔ C (3*q-1) := by
    have eq : X (U h) = 2^r*(3*d)-1 := by rw [← form]; unfold X; omega
    rw [eq]
    simpa only [q, Nat.mul_left_comm] using strip stable r (3*d) (by omega)
  have sy : C (9*U h+8) ↔ C (3*(3*q-1)+2) := by
    have eq : 9*U h+8 = 2^r*(9*d)-1 := by rw [← form]; omega
    have endeq : 3^r*(9*d)-1 = 3*(3*q-1)+2 := by
      have hh : 3^r*(9*d) = 9*q := by dsimp [q]; ac_rfl
      omega
    rw [eq, ← endeq]
    exact strip stable r (9*d) (by omega)
  have pre := (along stable 2 _).mp (sx.mp hx)
  have post : C (run 2 (3*(3*q-1)+2)) := by
    rcases cuts q hq ht with ⟨_, hm⟩ | ⟨hz,w,hw,htw,hl,hr⟩
    · rwa [← hm]
    · rw [hr]
      exact pw w hz hw htw (hl ▸ pre)
  obtain ⟨bx,by',_⟩ := bridge11 h
  rw [← by']
  apply (along stable 11 _).mp
  apply pv
  apply (along stable 11 _).mpr
  rw [bx]
  exact sy.mpr ((along stable 2 _).mpr post)
end Transfer
end TernaryBridge
