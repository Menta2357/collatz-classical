import First340

namespace Mer388
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add shortcut shortcut_even shortcut_odd)
open CollatzCharacterBridge.R370RegionNineSixteenthsShort (oddRun_endpoint)
open R370XArmDyadicPredecessor (evenRun)
open First340 (FirstHard FirstFail)

structure Guard (a i r b : Nat) : Prop where
  length : 7 ≤ r
  pos : 0 < b
  anchor : 4*a+3 = 3^(r-1)*b
  source : Y i + 1 = 2^r*(3*b)

variable {a i r b : Nat}

theorem scale (g : Guard a i r b) :
    3^r*b = 12*a+9 ∧ 3*X i+1 = 2^r*b := by
  have e : 3^r*b = 3*(3^(r-1)*b) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 3 (3^(r-1)), ← pow_succ,
        show r-1+1=r by have := g.length; omega]
  rw [← g.anchor] at e
  have f := g.source
  rw [Nat.mul_left_comm] at f
  unfold Y at f
  unfold X
  omega

theorem odd (g : Guard a i r b) : b%2=1 := by
  have e := g.anchor
  have f := Nat.mul_mod (3^(r-1)) b 2
  rcases Nat.mod_two_eq_zero_or_one b with h|h
  · rw [h, Nat.mul_zero, Nat.zero_mod, ← e] at f
    omega
  · exact h

theorem price (g : Guard a i r b) : i<a := by
  obtain ⟨e,f⟩ := scale g
  unfold X at f
  have low := Nat.mul_le_mul_right b
    (Nat.pow_le_pow_right (by decide : 0<3) g.length)
  have := g.pos
  have t : 2^r*b*3 ≤ 2*(3^r*b) := by
    have d := Nat.mul_le_mul_right b
      (Nat.pow_le_pow_left (by decide : 2≤3) (r-1))
    have l : r=r-1+1 := by have := g.length; omega
    rw [l, pow_succ, pow_succ, Nat.mul_right_comm (2^(r-1)) 2 b,
      Nat.mul_right_comm (3^(r-1)) 3 b]
    omega
  omega

theorem physical (g : Guard a i r b) :
    orbit (Y i) (r+2) = Y a ∧ orbit (X i) r = b ∧
    orbit (3*X i) (r+2) = X a := by
  obtain ⟨e,f⟩ := scale g
  have y := oddRun_endpoint g.source
  rw [Nat.mul_left_comm (3^r) 3, e] at y
  have v := oddRun_endpoint f
  rw [e] at v
  have ev := shortcut_even (x:=orbit (Y i) r) (by omega)
  have od := shortcut_odd (x:=shortcut (orbit (Y i) r)) (by omega)
  refine ⟨?_,?_,?_⟩
  · rw [orbit_add]
    change shortcut (shortcut (orbit (Y i) r)) = 27*a+20
    omega
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 1≤r by have := g.length; omega)
    rw [hd,pow_add, Nat.mul_assoc] at f
    have f1 : X i % 2 = 1 := by omega
    have o := shortcut_odd f1
    rw [hd, orbit_add]
    change orbit (shortcut (X i)) d = _
    rw [show shortcut (X i)=2^d*b by omega,evenRun]
  · have line : orbit (3*X i) r = 2^2*X a := by
      change orbit (3*X i) r = 2^2*(3*a+2)
      omega
    rw [orbit_add,line,evenRun]

theorem obstruction (g : Guard a i r b) (bad : FirstFail a) :
    ¬Converges b ∧ Converges (3*X i) := by
  obtain ⟨y,v,w⟩ := physical g
  have good : Converges (X a) := by
    by_contra no
    exact bad.1 (fun c => (no c).elim)
  constructor
  · intro cb
    have cv := (converges_shift (X i) r).mp (v.symm ▸ cb)
    have cy := (converges_shift (Y i) (r+2)).mpr (bad.2 i (price g) cv)
    rw [y] at cy
    exact bad.1 (fun _ => cy)
  · apply (converges_shift _ (r+2)).mp
    rw [w]
    exact good

theorem regional {h : Nat} (g : Guard a i r b) (bad : FirstFail a)
    (hard : FirstHard h) : 16*h < 9*(b+1) ∧ h<a := by
  have lt : 16*h < 9*(b+1) := by
    by_contra! no
    exact (obstruction g bad).1
      (R370RegionNineSixteenths.regionNineSixteenths h hard.2 b g.pos no)
  have low := Nat.mul_le_mul_right b
    (Nat.pow_le_pow_right (by decide : 0<3) g.length)
  have e := (scale g).1
  have := g.pos
  omega
end Mer388
