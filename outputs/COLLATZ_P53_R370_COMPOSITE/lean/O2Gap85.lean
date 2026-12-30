import TerrasClock

/-! Exact 85-step words, and additive bounds for the 60 steps left
after the cut. F is the physical shortcut step throughout. -/
namespace O2Gap85
open TerrasClock
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

-- The parity is forced by each integer equation. 0 = E and 1 = O.
inductive Word : Nat → List Nat → Nat → Prop
  | nil (x : Nat) : Word x [] x
  | even {x y z xs} (e : 2*y=x) (tail : Word y xs z) : Word x (0::xs) z
  | odd {x y z xs} (e : 2*y=3*x+1) (tail : Word y xs z) : Word x (1::xs) z

theorem Word.sound {x y : Nat} {xs : List Nat} (w : Word x xs y) :
    orbit x xs.length=y := by
  induction w with
  | nil => rfl
  | @even a b c tail e _ ih =>
    have step : orbit a 1=b := by
      change shortcut a=b
      have H := shortcut_even (x:=a) (by omega)
      omega
    rw [List.length_cons,Nat.add_comm,orbit_add,step,ih]
  | @odd a b c tail e _ ih =>
    have step : orbit a 1=b := by
      change shortcut a=b
      have H := shortcut_odd (x:=a) (by omega)
      omega
    rw [List.length_cons,Nat.add_comm,orbit_add,step,ih]

def blocks : Nat → List Nat
  | 0 => [1]
  | n+1 => 1::1::0::blocks n

private theorem halves (n u : Nat) : Word (2^n*u) (List.replicate n 0) u := by
  induction n with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; exact .nil _
  | succ n ih =>
    rw [List.replicate_succ]
    exact .even (by rw [Nat.pow_succ',Nat.mul_assoc]) ih

private theorem ooe (n u : Nat) (hu : 3≤u) :
    Word (8^n*(2*u)-5) (blocks n) (3*(9^n*u)-7) := by
  induction n generalizing u with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    exact .odd (by omega) (.nil _)
  | succ n ih =>
    let v := 8^n*(2*u)
    have hv : 3≤v := by
      have h := Nat.mul_le_mul_right (2*u) (Nat.one_le_pow n 8 (by decide))
      dsimp only [v]
      omega
    rw [Nat.pow_succ' (m:=8),Nat.mul_assoc,Nat.pow_succ 9,Nat.mul_assoc (9^n)]
    change Word (8*v-5) (1::1::0::blocks n) (3*(9^n*(9*u))-7)
    refine .odd (y:=12*v-7) (by omega) (.odd (y:=18*v-10) (by omega)
      (.even (y:=9*v-5) (by omega) ?_))
    have ev : 9*v=8^n*(2*(9*u)) := by dsimp only [v]; ac_rfl
    rw [ev]
    exact ih (9*u) (by omega)

theorem words85 (p u : Nat) (eq : 3*p+1=2^85*u) (hu : 41≤u) :
    Word p (1::List.replicate 84 0) u ∧
    Word (3*p-4) (blocks 28) (3^57*u-7) := by
  have l : 2*(2^84*u)=3*p+1 := by rw [←Nat.mul_assoc]; exact eq.symm
  have u3 := Nat.le_trans (by decide : 3≤41) hu
  have r : 3*p-4=8^28*(2*u)-5 := by
    rw [←Nat.mul_assoc,show (8:Nat)^28*2=2^85 by decide,←eq]
    clear eq l
    omega
  have h : 3^57*u-7=3*(9^28*u)-7 := by
    rw [←Nat.mul_assoc,show (3:Nat)*9^28=3^57 by decide]
  rw [r,h]
  exact ⟨.odd l (halves 84 u),ooe 28 u u3⟩

theorem prefix85 (p u : Nat) (eq : 3*p+1=2^85*u) (hu : 41≤u) :
    orbit p 85=u ∧ orbit (3*p-4) 85=3^57*u-7 := by
  obtain ⟨l,r⟩ := words85 p u eq hu
  exact ⟨l.sound,r.sound⟩

private theorem secondBook (p u : Nat) (eq : 3*p+1=2^85*u) (hu : 41≤u) :
    2^85*(3^57*u-7)=3^57*(3*p-4)+7579415111816731123068489391 := by
  have hl : 7≤3^57*u :=
    Nat.le_trans (Nat.le_trans (by decide : 7≤41) hu) (Nat.le_mul_of_pos_left u (by decide))
  have hr : 3*p-4+5=2^85*u := by
    have hu' := Nat.le_mul_of_pos_left u (by decide : 0<(2:Nat)^85)
    rw [←eq] at hu' ⊢
    clear eq
    omega
  refine Nat.add_right_cancel (show _+2^85*7 = _+2^85*7 from ?_)
  rw [←Nat.mul_add,Nat.sub_add_cancel hl,Nat.add_assoc,
      show 7579415111816731123068489391+(2:Nat)^85*7=3^57*5 by decide,
      ←Nat.mul_add,hr,Nat.mul_left_comm]

theorem books85 (p u : Nat) (eq : 3*p+1=2^85*u) (hu : 41≤u) :
    2^85*orbit p 85=3*p+1 ∧
    2^85*orbit (3*p-4) 85=3^57*(3*p-4)+7579415111816731123068489391 := by
  obtain ⟨l,r⟩ := prefix85 p u eq hu
  rw [l,r]
  exact ⟨eq.symm,secondBook p u eq hu⟩

-- For a book of n steps, the last invariant gives a lower bound
-- even when the start is even. Each odd step contributes at least one.
theorem additive (x n : Nat) :
    ∃ a B : Nat, 2^n*orbit x n=3^a*x+B ∧
      B+2^n≤3^n ∧ B<2^n*3^a ∧ 3^a≤2*B+1 := by
  induction n with
  | zero => exact ⟨0,0,by simp [orbit]⟩
  | succ n ih =>
    obtain ⟨a,B,book,cap,scaled,low⟩ := ih
    have H := Nat.one_le_pow n 2 (by decide)
    have H' := Nat.mul_le_mul_left (2^n) (Nat.one_le_pow a 3 (by decide))
    rw [Nat.mul_one] at H'
    rcases Nat.mod_two_eq_zero_or_one (orbit x n) with even|odd
    · refine ⟨a,B,?_,?_,?_,low⟩
      · rw [Nat.pow_succ,orbit_succ,Nat.mul_assoc,shortcut_even even,book]
      · rw [Nat.pow_succ',Nat.pow_succ' (m:=3)]; omega
      · rw [Nat.pow_succ',Nat.mul_assoc]; omega
    · refine ⟨a+1,3*B+2^n,?_,?_,?_,?_⟩
      · rw [Nat.pow_succ,orbit_succ,Nat.mul_assoc,shortcut_odd odd,Nat.mul_add,
            Nat.mul_one,Nat.mul_left_comm,book,Nat.pow_succ' (m:=3),Nat.mul_assoc]
        omega
      · rw [Nat.pow_succ',Nat.pow_succ' (m:=3)]; omega
      · rw [Nat.pow_succ',Nat.pow_succ' (m:=3),Nat.mul_assoc,Nat.mul_left_comm (2^n) 3]
        omega
      · rw [Nat.pow_succ']; omega

private theorem apart (u a b B D : Nat) (hu : 41≤u)
    (cap : B+2^60≤3^60) (low : 3^a≤2*B+1) (small : D<2^60*3^b) :
    3^a*u+B ≠ 3^b*(3^57*u-7)+D := by
  have pos := Nat.one_le_pow b 3 (by decide)
  have ep : 3^b*(3^57*u-7)+7*3^b = 3^57*(3^b*u) := by
    rw [Nat.mul_comm 7,Nat.mul_left_comm (3^57),←Nat.mul_add,
        Nat.sub_add_cancel (by simp only [Nat.reducePow]; omega)]
  intro equality
  have E : 3^a*u+B+7*3^b = 3^57*(3^b*u)+D := by
    rw [equality,Nat.add_right_comm,ep]
  clear equality ep
  rcases Nat.lt_or_ge a (57+b) with lt|ge
  · have h := Nat.mul_le_mul_right u
      (Nat.pow_le_pow_right (by decide : 0<3) (by omega : a≤56+b))
    rw [Nat.pow_add,Nat.mul_assoc] at h
    have large := Nat.mul_le_mul_left (3^b) hu
    simp only [Nat.reducePow] at cap E h
    omega
  · have h := Nat.pow_le_pow_right (by decide : 0<3) ge
    have hs := Nat.mul_le_mul_right u h
    rw [Nat.pow_add,Nat.mul_assoc] at hs
    rw [Nat.pow_add] at h
    simp only [Nat.reducePow] at E small hs h
    omega

theorem separate60 (u : Nat) (hu : 41≤u) :
    orbit u 60 ≠ orbit (3^57*u-7) 60 := by
  obtain ⟨a,B,x,cap,_,low⟩ := additive u 60
  obtain ⟨b,D,y,_,small,_⟩ := additive (3^57*u-7) 60
  intro eq
  rw [eq,y] at x
  exact apart u a b B D hu cap low small x.symm

theorem mismatch145 (p u : Nat) (eq : 3*p+1=2^85*u) (hu : 41≤u) :
    orbit p 145 ≠ orbit (3*p-4) 145 := by
  obtain ⟨l,r⟩ := prefix85 p u eq hu
  rw [show 145=85+60 by rfl,orbit_add,orbit_add (3*p-4),l,r]
  exact separate60 u hu

end O2Gap85
