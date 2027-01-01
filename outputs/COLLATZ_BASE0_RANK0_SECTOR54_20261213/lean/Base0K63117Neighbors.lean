import Base0K1117EvenReturn

/-! A physical connector from odd binary reserves of the K pair to adjacent
    arms, with one explicitly activated neighboring meeting phase. -/
namespace Base0K63117Neighbors

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open Base0Direct27 (Book)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private theorem fromPath {x j z s B : Nat} {w : String}
    (p : Path x j z s B w) : Book x j z s B :=
  ⟨p.1, p.2.1, p.2.2.1⟩

private theorem composeBook {x y z j k s t B D : Nat}
    (p : Book x j y s B) (q : Book y k z t D) :
    Book x (j+k) z (s+t) (3^t*B+2^j*D) := by
  obtain ⟨hx, hxs, hxB⟩ := p
  obtain ⟨hy, hys, hyB⟩ := q
  exact ⟨by rw [orbit_add, hx, hy], by rw [oddCount_add, hx, hxs, hys],
    by rw [additive_add, hx, hys, hxB, hyB]⟩

def cycleCost : Nat → Nat
  | 0 => 0
  | n+1 => 3^n+4*cycleCost n

private theorem oeStep (t : Nat) : Path (1+4*t) 2 (1+3*t) 1 1 "OE" := by
  have p : Path 1 2 1 1 1 "OE" := by unfold Path; decide +kernel
  exact liftAffine (z:=1) p (by decide) (by decide) t

/-- The variable word `(OE)^n`, certified by physical two-step paths. -/
theorem cycleBook (n c : Nat) :
    Book (1+4^n*c) (2*n) (1+3^n*c) n (cycleCost n) := by
  induction n generalizing c with
  | zero =>
      simp [Book, cycleCost, orbit, oddCount, additive]
  | succ n ih =>
      have first := oeStep (4^n*c)
      have rest := ih (3*c)
      have firstStart : 1+4^(n+1)*c = 1+4*(4^n*c) := by
        rw [Nat.pow_succ]; ac_rfl
      have restStart : 1+4^n*(3*c) = 1+3*(4^n*c) := by ac_rfl
      have restEnd : 1+3^n*(3*c) = 1+3^(n+1)*c := by
        rw [Nat.pow_succ]; ac_rfl
      rw [← firstStart] at first
      rw [restStart, restEnd] at rest
      have joined := composeBook (fromPath first) rest
      simpa only [show 2+2*n=2*(n+1) by omega,
        show 1+n=n+1 by omega,
        show (3:Nat)^n*1=3^n by omega,
        show (2:Nat)^2=4 by decide, cycleCost] using joined

private theorem oddTail (t : Nat) : Path (1+2*t) 1 (2+3*t) 1 1 "O" := by
  have p : Path 1 1 2 1 1 "O" := by unfold Path; decide +kernel
  exact liftAffine (z:=1) p (by decide) (by decide) t

private theorem highPrefix (t : Nat) :
    Path (8+72*t) 3 (1+9*t) 0 0 "EEE" := by
  have p : Path 8 3 1 0 0 "EEE" := by unfold Path; decide +kernel
  exact liftAffine (z:=9) p (by decide) (by decide) t

def K (n v : Nat) : Nat := 1+2*4^(n+1)*v
def T (n v : Nat) : Nat := 3^(n+2)*v

/-- `(OE)^(n+1) O` on the first arm, `EEE(OE)^n` on the second. -/
theorem adjacentBooks (n v : Nat) :
    Book (K n v) (2*n+3) (2+T n v) (n+2)
      (3*cycleCost (n+1)+2^(2*(n+1))) ∧
    Book (9*K n v-1) (2*n+3) (1+T n v) n
      (8*cycleCost n) := by
  have low := cycleBook (n+1) (2*v)
  have lowTail := oddTail (3^(n+1)*v)
  have lowStart : K n v=1+4^(n+1)*(2*v) := by unfold K; ac_rfl
  have lowMiddle : 1+3^(n+1)*(2*v)=1+2*(3^(n+1)*v) := by ac_rfl
  have lowEnd : 2+3*(3^(n+1)*v)=2+T n v := by
    unfold T
    have power : 3^(n+2)=3^(n+1)*3 := by
      calc
        3^(n+2) = 3^((n+1)+1) := congrArg (fun z : Nat => 3^z) (by omega)
        _ = 3^(n+1)*3 := by rw [Nat.pow_succ]
    rw [power]
    ac_rfl
  rw [← lowStart, lowMiddle] at low
  rw [lowEnd] at lowTail
  have lowBook := composeBook low (fromPath lowTail)
  have pref := highPrefix (4^n*v)
  have high := cycleBook n (9*v)
  have kForm : K n v=1+8*(4^n*v) := by
    unfold K
    rw [Nat.pow_succ, show (8:Nat)=2*4 by decide]
    ac_rfl
  have highStart : 9*K n v-1=8+72*(4^n*v) := by rw [kForm]; omega
  have highMiddle : 1+9*(4^n*v)=1+4^n*(9*v) := by ac_rfl
  have highEnd : 1+3^n*(9*v)=1+T n v := by
    unfold T
    rw [Nat.pow_add, show (3:Nat)^2=9 by decide]
    ac_rfl
  rw [← highStart] at pref
  rw [← highMiddle, highEnd] at high
  have highBook := composeBook (fromPath pref) high
  constructor
  · simpa only [show 2*(n+1)+1=2*n+3 by omega,
      show (n+1)+1=n+2 by omega,
      show (3:Nat)^1=3 by decide, Nat.mul_one] using lowBook
  · simpa only [show 3+2*n=2*n+3 by omega,
      Nat.zero_add, show (2:Nat)^3=8 by decide,
      Nat.mul_zero, Nat.zero_add] using highBook

private theorem powCompare (n : Nat) : 3^n≤4^n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have a := Nat.mul_le_mul_right 3 ih
      have b : 4^n*3≤4^n*4 := Nat.mul_le_mul_left (4^n) (by decide)
      omega

/-- The stronger price holds even at the boundary `m=1`. -/
theorem strictRank (n v : Nat) (hv : 0<v) :
    2*(T n v+2)<3*K n v := by
  have cmp : 3^n*v≤4^n*v := Nat.mul_le_mul_right v (powCompare n)
  have pos : 0<4^n*v := Nat.mul_pos (Nat.pow_pos (by decide)) hv
  have tForm : T n v=9*(3^n*v) := by
    unfold T
    rw [Nat.pow_add, show (3:Nat)^2=9 by decide]
    ac_rfl
  have kForm : K n v=1+8*(4^n*v) := by
    unfold K
    rw [Nat.pow_succ, show (8:Nat)=2*4 by decide]
    ac_rfl
  rw [tForm, kForm]
  omega

private theorem upperMeetTail (r : Nat) :
    Path (3+16*r) 4 (2+9*r) 2 5 "OOEE" := by
  have p : Path 3 4 2 2 5 "OOEE" := by unfold Path; decide +kernel
  exact liftAffine (z:=1) p (by decide) (by decide) r

private theorem lowerMeetTail (r : Nat) :
    Path (2+16*r) 4 (2+9*r) 2 14 "EOEO" := by
  have p : Path 2 4 2 2 14 "EOEO" := by unfold Path; decide +kernel
  exact liftAffine (z:=1) p (by decide) (by decide) r

/-- A concrete neighbor consumer on the explicit phase `t ≡ 1 (mod 16)`. -/
theorem adjacentMeet {t : Nat} (phase : t%16=1) :
    Book (2+t) 4 (2+9*(t/16)) 2 5 ∧
    Book (1+t) 4 (2+9*(t/16)) 2 14 := by
  let r := t/16
  have form : t=1+16*r := by dsimp [r]; omega
  have a := upperMeetTail r
  have b := lowerMeetTail r
  rw [show 3+16*r=2+t by omega] at a
  rw [show 2+16*r=1+t by omega] at b
  exact ⟨fromPath a, fromPath b⟩

/-- A full meeting subfamily of K; all other adjacent phases remain open. -/
theorem meetFromK (n v : Nat) (phase : (T n v)%16=1) :
    let z := 2+9*((T n v)/16)
    Book (K n v) (2*n+7) z (n+4)
      (9*(3*cycleCost (n+1)+2^(2*(n+1)))+2^(2*n+3)*5) ∧
    Book (9*K n v-1) (2*n+7) z (n+2)
      (9*(8*cycleCost n)+2^(2*n+3)*14) := by
  dsimp only
  obtain ⟨low, high⟩ := adjacentBooks n v
  obtain ⟨tailLow, tailHigh⟩ := adjacentMeet phase
  have a := composeBook low tailLow
  have b := composeBook high tailHigh
  constructor
  · simpa only [show (2*n+3)+4=2*n+7 by omega,
      show (n+2)+2=n+4 by omega,
      show (3:Nat)^2=9 by decide] using a
  · simpa only [show (2*n+3)+4=2*n+7 by omega,
      show n+2=n+2 by rfl,
      show (3:Nat)^2=9 by decide] using b

/-- The A exit with x=4+8j enters the same adjacent-pair interface. -/
theorem adjacentFromA (j : Nat) :
    Book (4+8*j) 3 (2+3*j) 1 4 ∧
    Book (3*(4+8*j)-4) 3 (1+3*j) 0 0 := by
  have a0 : Path 4 3 2 1 4 "EEO" := by unfold Path; decide +kernel
  have b0 : Path 8 3 1 0 0 "EEE" := by unfold Path; decide +kernel
  have a := liftAffine (da:=8) (db:=3) (z:=1) a0 (by decide) (by decide) j
  have b := liftAffine (da:=24) (db:=3) (z:=3) b0 (by decide) (by decide) j
  rw [show 8+24*j=3*(4+8*j)-4 by omega] at b
  exact ⟨fromPath a, fromPath b⟩

theorem meetFromA (j : Nat) (phase : (3*j)%16=1) :
    let z := 2+9*((3*j)/16)
    Book (4+8*j) 7 z 3 76 ∧
    Book (3*(4+8*j)-4) 7 z 2 112 := by
  dsimp only
  obtain ⟨a,b⟩ := adjacentFromA j
  obtain ⟨ta,tb⟩ := adjacentMeet phase
  have aa := composeBook a ta
  have bb := composeBook b tb
  constructor
  · simpa only [show 3+4=7 by decide, show 1+2=3 by decide,
      show (3:Nat)^2=9 by decide, show (2:Nat)^3=8 by decide,
      show 9*4+8*5=76 by decide] using aa
  · simpa only [show 3+4=7 by decide, show 0+2=2 by decide,
      show (3:Nat)^2=9 by decide, show (2:Nat)^3=8 by decide,
      Nat.mul_zero, Nat.zero_add, show 8*14=112 by decide] using bb

/-- An infinite explicitly activated K subfamily, including `k=73`. -/
theorem meetKFirstReserve (j : Nat) :
    Book (73+128*j) 7 (47+81*j) 4 103 ∧
    Book (656+1152*j) 7 (47+81*j) 2 112 := by
  have phase : (T 0 (9+16*j))%16=1 := by unfold T; omega
  have h := meetFromK 0 (9+16*j) phase
  dsimp only at h
  have kForm : K 0 (9+16*j)=73+128*j := by unfold K; omega
  have highForm : 9*(73+128*j)-1=656+1152*j := by omega
  have terminal : 2+9*(T 0 (9+16*j)/16)=47+81*j := by
    unfold T
    omega
  rw [kForm, highForm, terminal] at h
  simpa only [cycleCost, Nat.pow_zero, Nat.pow_one, Nat.mul_zero,
    Nat.zero_add, Nat.mul_one, Nat.add_zero] using h

/-- An infinite explicitly activated A exit, including `x=92`. -/
theorem meetAExit (j : Nat) :
    Book (92+128*j) 7 (20+27*j) 3 76 ∧
    Book (272+384*j) 7 (20+27*j) 2 112 := by
  have phase : (3*(11+16*j))%16=1 := by omega
  have h := meetFromA (11+16*j) phase
  dsimp only at h
  have xForm : 4+8*(11+16*j)=92+128*j := by omega
  have yForm : 3*(92+128*j)-4=272+384*j := by omega
  have terminal : 2+9*((3*(11+16*j))/16)=20+27*j := by omega
  rw [xForm, yForm, terminal] at h
  exact h

end Base0K63117Neighbors
