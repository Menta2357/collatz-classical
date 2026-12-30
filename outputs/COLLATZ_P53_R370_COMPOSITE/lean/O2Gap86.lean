import TerrasClock

/-! Unsynchronised physical cuts for the complement in row (232,243).
All arguments are in the natural numbers for the original shortcut orbit. -/
namespace O2Gap86
open TerrasClock
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private theorem next (x n : Nat) :
    2^(n+1)*orbit x (n+1)=2^n*orbit x n ∨
    2^(n+1)*orbit x (n+1)=3*(2^n*orbit x n)+2^n := by
  rw [Nat.pow_succ,orbit_succ,Nat.mul_assoc]
  rcases Nat.mod_two_eq_zero_or_one (orbit x n) with even|odd
  · exact .inl (by rw [shortcut_even even])
  · right
    rw [shortcut_odd odd,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]

-- Either all steps attained the odd upper bound or one step saved
-- a factor of three, allowing for the integer additive term.
theorem upper (x n : Nat) :
    2^n*orbit x n + 2^n = 3^n*x + 3^n ∨
    3*(2^n*orbit x n + 2^n) ≤ 3^n*x + 2*3^n := by
  induction n with
  | zero => left; simp [orbit]
  | succ n ih =>
    have le := Nat.pow_le_pow_left (by decide : 2≤3) n
    have e : 3^(n+1)*x=3*(3^n*x) := by rw [Nat.pow_succ',Nat.mul_assoc]
    have h := next x n
    rw [e,(Nat.pow_succ' (m:=3))]
    rcases h with ev|od
    · right
      rw [ev,(Nat.pow_succ' (m:=2))]
      omega
    · rw [od,(Nat.pow_succ' (m:=2))]
      omega

theorem lower (y n : Nat) :
    2^n*orbit y n = y ∨ 3*y ≤ 2^n*orbit y n := by
  induction n with
  | zero => left; simp [orbit]
  | succ n ih =>
    have h := next y n
    have hp := Nat.one_le_pow n 2 (by decide)
    omega

-- No enumeration of suffixes is needed. The lower endpoint is written
-- without a truncated subtraction.
theorem separate (x y n : Nat) (hx : 3≤x) (hn : 0<n)
    (lo : 3^n*x < y+3^n) (hi : y<3^n*x) : orbit x n ≠ orbit y n := by
  have up := upper x n
  have dn := lower y n
  have e := Nat.one_le_pow n 2 (by decide)
  have hp : 2^n<3^n := Nat.pow_lt_pow_left (by decide : 2<3) (Nat.ne_of_gt hn)
  have size := Nat.mul_le_mul_left (3^n) hx
  rw [Nat.mul_comm _ 3] at size
  intro eq
  rw [eq] at up
  rcases up with up|up <;> rcases dn with dn|dn <;> omega

private theorem evenRun (u h : Nat) : orbit (2^h*u) h = u := by
  induction h with
  | zero => simp [orbit]
  | succ h ih =>
    rw [Nat.pow_succ',Nat.mul_assoc, Nat.add_comm h 1,orbit_add]
    have ev : orbit (2*(2^h*u)) 1 = 2^h*u := by
      change shortcut (2*(2^h*u)) = _
      have e := shortcut_even (x:=2*(2^h*u)) (by omega)
      omega
    rw [ev,ih]

private theorem twoOdd (u : Nat) (hu : 3≤u) :
    orbit (4*u-5) 2=9*u-10 := by
  have e1 : shortcut (4*u-5) = 6*u-7 := by
    have h := shortcut_odd (x:=4*u-5) (by omega)
    omega
  have h := shortcut_odd (x:=6*u-7) (by omega)
  change shortcut (shortcut (4*u-5)) = _
  rw [e1]
  omega

private theorem block (v : Nat) (hv : 3≤v) :
    orbit (8*v-5) 3=9*v-5 := by
  rw [show 8*v=4*(2*v) by omega,orbit_succ,twoOdd (2*v) (by omega)]
  have h := shortcut_even (x:=9*(2*v)-10) (by omega)
  omega

private theorem blocks (j u : Nat) (hu : 3≤u) :
    orbit (8^j*(4*u)-5) (3*j)=4*(9^j*u)-5 := by
  induction j generalizing u with
  | zero => simp [orbit]
  | succ j ih =>
    have pos : 1≤8^j := Nat.one_le_pow j 8 (by decide)
    have h := Nat.mul_le_mul_right (4*u) pos
    rw [(Nat.pow_succ' (m:=8)),Nat.mul_assoc,Nat.mul_succ,Nat.add_comm _ 3,orbit_add,
      block (8^j*(4*u)) (by omega)]
    rw [show 9*(8^j*(4*u))=8^j*(4*(9*u)) by ac_rfl,
        ih (9*u) (by omega),Nat.pow_succ 9,Nat.mul_assoc]

private theorem firstOdd (p w : Nat) (eq : 3*p+1=2*w) :
    orbit p 1=w := by
  change shortcut p=w
  have E := shortcut_odd (x:=p) (by omega)
  omega

theorem prefix86 (p u : Nat) (eq : 3*p+1=2^86*u) (hu : 6≤u) :
    orbit p 86=u ∧ orbit (3*p-4) 86=3^58*u-10 := by
  have hu3 : 3≤u := Nat.le_trans (by decide : 3≤6) hu
  constructor
  · have step := firstOdd p (2^85*u) (by rw [←Nat.mul_assoc]; exact eq)
    rw [show 86=1+85 by rfl,orbit_add,step,evenRun]
  · have start : 3*p-4=8^28*(4*u)-5 := by
      rw [←Nat.mul_assoc, show (8:Nat)^28*4=2^86 by decide, ←eq]
      clear eq hu hu3; omega
    have h := Nat.mul_le_mul_right u (Nat.one_le_pow 28 9 (by decide))
    rw [Nat.one_mul] at h
    rw [start,show 86=3*28+2 by rfl,orbit_add,blocks 28 u hu3,
        twoOdd (9^28*u) (Nat.le_trans hu3 h),←Nat.mul_assoc,show (9:Nat)*9^28=3^58 by decide]

private theorem gapStep (u D : Nat) (hu : 6≤u) (hd : 29<D) (odd : D%2=1) :
    3≤shortcut u ∧ D*shortcut u < shortcut (D*u-10) + D ∧
    shortcut (D*u-10)<D*shortcut u := by
  have large := Nat.mul_le_mul_left D hu
  rw [Nat.mul_comm _ 6] at large
  have same : (D*u-10)%2=u%2 := by
    have H : (D*u)%2 = u%2 := by rw [Nat.mul_mod,odd,Nat.one_mul,Nat.mod_mod]
    omega
  rcases Nat.mod_two_eq_zero_or_one u with even|one
  · have x := shortcut_even even
    have y := shortcut_even (same.trans even)
    have H := congrArg (fun z => D*z) x
    dsimp only at H
    rw [Nat.mul_left_comm D 2] at H
    omega
  · have x := shortcut_odd one
    have y := shortcut_odd (same.trans one)
    have H := congrArg (fun z => D*z) x
    dsimp only at H
    rw [Nat.mul_left_comm D 2,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm D 3] at H
    omega

theorem gap87 (u : Nat) (hu : 6≤u) :
    3≤shortcut u ∧
    3^58*shortcut u < shortcut (3^58*u-10) + 3^58 ∧
    shortcut (3^58*u-10)<3^58*shortcut u :=
  gapStep u (3^58) hu (by decide) (by decide)

theorem mismatch145 (p u : Nat) (eq : 3*p+1=2^86*u) (hu : 6≤u) :
    orbit p 145 ≠ orbit (3*p-4) 145 := by
  obtain ⟨e,f⟩ := prefix86 p u eq hu
  obtain ⟨bound,lo,hi⟩ := gap87 u hu
  rw [show 145=87+58 by rfl,orbit_add,orbit_add (3*p-4),
    orbit_succ p 86,orbit_succ (3*p-4) 86,e,f]
  exact separate _ _ 58 bound (by decide) lo hi

end O2Gap86
