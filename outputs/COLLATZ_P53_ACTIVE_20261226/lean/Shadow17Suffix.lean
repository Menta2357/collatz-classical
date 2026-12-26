import Shadow17Books
namespace Shadow17Suffix
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Shadow17Books (c)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def p (i : Nat) : Nat := match i with
  | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 3 | 4 => 3 | 5 => 4 | _ => 4
def d (i : Nat) : Nat := match i with
  | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 1 | 4 => 1 | 5 => 2 | _ => 1
def b (i : Nat) : Nat := match i with
  | 0 => 5 | 1 => 7 | 2 => 7 | 3 => 7 | 4 => 5 | 5 => 7 | _ => 5
def w0 (i : Nat) : Nat := match i with
  | 0 => 3 | 1 => 4 | 2 => 6 | 3 => 6 | 4 => 5 | 5 => 6 | _ => 6

theorem evenPeel (h d : Nat) : orbit (2^h*d) h=d := by
  induction h with
  | zero => simp [orbit]
  | succ h ih =>
    have step := meet_sound ⟨0,2⟩ 1 ⟨0,1⟩ 0 (by decide +kernel) (2^h*d)
    change orbit (0+2*(2^h*d)) 1=0+1*(2^h*d) at step
    simp only [Nat.zero_add,Nat.one_mul] at step
    rw [show 2^(h+1)*d=2*(2^h*d) by rw [Nat.pow_succ]; ac_rfl,
      show h+1=1+h by omega,orbit_add,step,ih]

-- All seven fixed paths are checked at the smallest planned divergence clock;
-- the remaining large dyadic valuation is paid by evenPeel, not by an extra search.
theorem fixed (i t y : Nat) (hi : i<7) (ht : 18≤t)
    (eq : 3^(p i)*t=c i+2^(w0 i)*y) :
    orbit (2^(d i)*t-b i) (w0 i+d i)=y := by
  have cases : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  rcases cases with h|h|h|h|h|h|h <;> subst i
  · change 9*t=17+8*y at eq
    change orbit (2*t-5) 4=y
    have r : t%8=1 := by omega
    let j := (t-9)/8
    have h : t=9+8*j := by unfold j;omega
    have H := meet_sound ⟨13,16⟩ 4 ⟨8,9⟩ 0 (by decide +kernel) j
    dsimp only [Prog.at] at H
    rw [show 2*t-5=13+16*j by omega]
    have yEq : y=8+9*j := by omega
    rwa [yEq]
  · change 27*t=25+16*y at eq
    change orbit (4*t-7) 6=y
    have r : t%16=11 := by omega
    let j := (t-11)/16
    have h : t=11+16*j := by unfold j;omega
    have H := meet_sound ⟨37,64⟩ 6 ⟨17,27⟩ 0 (by decide +kernel) j
    dsimp only [Prog.at] at H
    rw [show 4*t-7=37+64*j by omega]
    have yEq : y=17+27*j := by omega
    rwa [yEq]
  · change 81*t=37+64*y at eq
    change orbit (4*t-7) 8=y
    have r : t%64=21 := by omega
    let j := (t-21)/64
    have h : t=21+64*j := by unfold j;omega
    have H := meet_sound ⟨77,256⟩ 8 ⟨26,81⟩ 0 (by decide +kernel) j
    dsimp only [Prog.at] at H
    rw [show 4*t-7=77+256*j by omega]
    have yEq : y=26+81*j := by omega
    rwa [yEq]
  · change 27*t=55+64*y at eq
    change orbit (2*t-7) 7=y
    have r : t%64=21 := by omega
    let j := (t-21)/64
    have h : t=21+64*j := by unfold j;omega
    have H := meet_sound ⟨35,128⟩ 7 ⟨8,27⟩ 0 (by decide +kernel) j
    dsimp only [Prog.at] at H
    rw [show 2*t-7=35+128*j by omega]
    have yEq : y=8+27*j := by omega
    rwa [yEq]
  · change 27*t=41+32*y at eq
    change orbit (2*t-5) 6=y
    have r : t%32=11 := by omega
    let j := (t-11)/32
    have h : t=11+32*j := by unfold j;omega
    have H := meet_sound ⟨17,64⟩ 6 ⟨8,27⟩ 0 (by decide +kernel) j
    dsimp only [Prog.at] at H
    rw [show 2*t-5=17+64*j by omega]
    have yEq : y=8+27*j := by omega
    rwa [yEq]
  · change 81*t=61+64*y at eq
    change orbit (4*t-7) 8=y
    have r : t%64=45 := by omega
    let j := (t-45)/64
    have h : t=45+64*j := by unfold j;omega
    have H := meet_sound ⟨173,256⟩ 8 ⟨56,81⟩ 0 (by decide +kernel) j
    dsimp only [Prog.at] at H
    rw [show 4*t-7=173+256*j by omega]
    have yEq : y=56+81*j := by omega
    rwa [yEq]
  · change 81*t=91+64*y at eq
    change orbit (2*t-5) 7=y
    have r : t%64=43 := by omega
    let j := (t-43)/64
    have h : t=43+64*j := by unfold j;omega
    have H := meet_sound ⟨81,128⟩ 7 ⟨53,81⟩ 0 (by decide +kernel) j
    dsimp only [Prog.at] at H
    rw [show 2*t-5=81+128*j by omega]
    have yEq : y=53+81*j := by omega
    rwa [yEq]

theorem full (i t w y : Nat) (hi : i<7) (ht : 18≤t) (hw : w0 i≤w)
    (eq : 3^(p i)*t=c i+2^w*y) :
    orbit (2^(d i)*t-b i) (w+d i)=y := by
  have E : w=w0 i+(w-w0 i) := by omega
  have e : 3^(p i)*t=c i+2^(w0 i)*(2^(w-w0 i)*y) := by
    conv at eq => rhs; rw [E,Nat.pow_add,Nat.mul_assoc]
    exact eq
  have H := fixed i t (2^(w-w0 i)*y) hi ht e
  rw [show w+d i=(w0 i+d i)+(w-w0 i) by omega,orbit_add,H,evenPeel]
end Shadow17Suffix
