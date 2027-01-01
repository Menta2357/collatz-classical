import R370Direct64SwapDelta
import R370O2Bridge127
import R370ReserveXVeto62

namespace O2Reserve232
open Pruned370 (Prog meet meet_sound trace)
open NexoReserveShiftedSeedRouter (Route O K x_eval y_eval)
open R370ReserveXVeto62 (trace_slope)
open CollatzCharacterBridge.CoberturaInverted (X Y)
open TerrasClock (orbit orbit_add)

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

-- Equality of the two affine traces forces a common ratio of slopes.
private theorem slopes {a b : Prog} {t s : Nat} (h : meet a t b s = true) :
    ∃ x y : Nat, (2^s * 3^x)*a.d = (2^t * 3^y)*b.d := by
  unfold meet at h
  split at h
  next p q ha hb =>
    have eq : p = q := of_decide_eq_true h
    subst q
    refine ⟨R370ReserveXVeto62.oddCount a.a t, R370ReserveXVeto62.oddCount b.a s, ?_⟩
    rw [Nat.mul_assoc, Nat.mul_assoc (2^t), ← trace_slope t a p ha, ← trace_slope s b p hb]
    ac_rfl
  next => contradiction

private theorem odd3 (n : Nat) : 3^n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem clocks (p : Route) (hd : 0 < p.d)
    (ok : NexoReserveShiftedSeedRouter.Good p) : p.sx + p.ty = p.tx + p.sy := by
  obtain ⟨x,y,hx⟩ := slopes ok.1
  obtain ⟨u,v,hy⟩ := slopes ok.2
  change (2^p.sx * 3^x)*(3*p.d) = (2^p.tx * 3^y)*(3*(K p).d) at hx
  change (2^p.ty * 3^u)*(27*(K p).d) = (2^p.sy * 3^v)*(27*p.d) at hy
  have E : 2^(p.sx+p.ty)*3^(x+u) = 2^(p.tx+p.sy)*3^(y+v) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<27*(3*p.d) from Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hd))
    simp only [Nat.pow_add]
    calc
      _ = (2^p.ty * 3^u)*27*((2^p.sx * 3^x)*(3*p.d)) := by ac_rfl
      _ = (2^p.tx * 3^y)*3*((2^p.ty * 3^u)*(27*(K p).d)) := by rw [hx]; ac_rfl
      _ = _ := by rw [hy]; ac_rfl
  exact Base0K1L15.uniqueOddPow _ _ _ _ (odd3 _) (odd3 _) E

private theorem seed22 (p : Route) (v : Nat) :
    orbit (X ((K p).eval v)) 22 = orbit (Y ((K p).eval v)) 22 := by
  have base := meet_sound ⟨3*(8192*319-1)+2,3*2^22⟩ 22 ⟨27*(8192*319-1)+20,27*2^22⟩ 22
    (by decide +kernel) (p.u+p.V*v)
  rw [R370OrbitAdapter.orbit_eq, R370OrbitAdapter.orbit_eq] at base
  have e : (K p).eval v = (8192*319-1)+2^22*(p.u+p.V*v) := by
    simp only [K,Prog.eval,Nat.reducePow,Nat.mul_assoc,Nat.mul_add]
    omega
  rw [e]
  unfold X Y
  simp only [Prog.eval, Nat.reducePow, Nat.mul_add, Nat.mul_assoc] at base ⊢
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using base

private theorem extend {x y t s : Nat} (h : orbit x t = orbit y s) (n : Nat) :
    orbit x (t+n) = orbit y (s+n) := by
  rw [orbit_add, orbit_add, h]

-- Synchronize at 155. The corresponding seed time is at least 22.
theorem cut_meets (j : Nat) (cut : R370ReserveShiftedSeedActive.Cut j) :
    orbit (X j) 155 = orbit (Y j) 155 := by
  obtain ⟨p,⟨_,_,hd,tx,_,ty,_,ok⟩,v,rfl⟩ := cut
  have ce := clocks p hd ok
  have hx := meet_sound _ _ _ _ ok.1 v
  have hy := meet_sound _ _ _ _ ok.2 v
  rw [x_eval, x_eval, R370OrbitAdapter.orbit_eq, R370OrbitAdapter.orbit_eq] at hx
  rw [y_eval, y_eval, R370OrbitAdapter.orbit_eq, R370OrbitAdapter.orbit_eq] at hy
  have ex := extend hx (155-p.tx)
  have ey := extend hy (155-p.ty)
  have e := extend (seed22 p v) (p.sx+(155-p.tx)-22)
  rw [show p.tx+(155-p.tx)=155 by omega] at ex
  rw [show p.ty+(155-p.ty)=155 by omega, show p.sy+(155-p.ty)=p.sx+(155-p.tx) by omega] at ey
  rw [show 22+(p.sx+(155-p.tx)-22)=p.sx+(155-p.tx) by omega] at e
  exact ex.trans (e.trans ey)

private def parity (p : Prog) (n b : Nat) : Bool :=
  match trace n p with
  | none => false
  | some a => decide (a.a%2=b ∧ a.d%2=0)

private theorem parity_sound (p : Prog) (n b : Nat) (ok : parity p n b = true) (v : Nat) :
    orbit (p.eval v) n % 2 = b := by
  unfold parity at ok
  split at ok
  next => contradiction
  next a eq =>
    obtain ⟨ha,hd⟩ : a.a%2=b ∧ a.d%2=0 := of_decide_eq_true ok
    rw [← R370OrbitAdapter.orbit_eq, Pruned370.trace_sound n p a eq v]
    unfold Prog.eval
    rw [Nat.add_mod, Nat.mul_mod, hd, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod, ha]

-- The two remaining clock lengths are 145 and 115. The residue of p
-- fixes both final parity bits for every value of the free parameter.
private theorem mismatch (p n : Nat) (hp : (p+1)%2^146=0) (hn : n=145 ∨ n=115) :
    orbit p n ≠ orbit (3*p-4) n := by
  let a : Prog := ⟨2^146-1,2^146⟩
  let b : Prog := ⟨3*2^146-7,3*2^146⟩
  obtain ⟨v,e⟩ : ∃ v, p = a.eval v ∧ 3*p-4 = b.eval v := by
    refine ⟨(p+1)/2^146-1,?_⟩
    simp only [a,b,Prog.eval,Nat.reducePow] at hp ⊢
    omega
  have pa : parity a n 1=true := by
    rcases hn with rfl|rfl <;> decide +kernel
  have pb : parity b n 0=true := by
    rcases hn with rfl|rfl <;> decide +kernel
  intro eq
  have h := parity_sound a n 1 pa v
  rw [← e.1, eq, e.2, parity_sound b n 0 pb v] at h
  contradiction

theorem noCut (j p t : Nat) (ht : t=10 ∨ t=40) (hp : (p+1)%2^146=0)
    (hx : orbit (X j) t = p) (hy : orbit (Y j) t = 3*p-4) :
    ¬ R370ReserveShiftedSeedActive.Cut j := by
  intro cut
  have h := cut_meets j cut
  rw [show 155=t+(155-t) by omega, orbit_add, orbit_add, hx, hy] at h
  exact mismatch p (155-t) hp (by omega) h

end O2Reserve232
