import TailH200Common27Minus7V2
namespace TailH200Gap12FrontierV2
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open TailH200Common27Minus7V2 (Port evenA evenB)
open TailH200ZeroCRTV2 (D)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def origin (z : Nat) := 283+8192*z
def lower (z : Nat) := 2051+59049*z
def upperSource (z : Nat) := 2039+59049*z

theorem physical (z : Nat) : orbit (origin z) 13=lower z ∧
    orbit (27*origin z-7) 13=upperSource z := by
  constructor
  · exact meet_sound ⟨283,8192⟩ 13 ⟨2051,59049⟩ 0 (by decide +kernel) z
  · have H := meet_sound ⟨7634,221184⟩ 13 ⟨2039,59049⟩ 0 (by decide +kernel) z
    dsimp only [Prog.at] at H
    rw [show 27*origin z-7=7634+221184*z by unfold origin;omega]
    exact H

theorem portGap12 (z : Nat) : Port (origin z) ↔
    (Converges (upperSource z) → Converges (lower z)) := by
  obtain ⟨L,R⟩ := physical z
  have x := converges_shift (origin z) 13
  have y := converges_shift (27*origin z-7) 13
  rw [L] at x
  rw [R] at y
  exact ⟨fun h c => x.mpr (h (y.mp c)),fun h c => x.mp (h (y.mpr c))⟩

theorem noEarlyDescent (z : Nat) (i : Nat) (hi : i≤13) : origin z≤orbit (origin z) i := by
  have choices : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Nat.le_refl _
  · have H := meet_sound ⟨283,8192⟩ 1 ⟨425,12288⟩ 0 (by decide +kernel) z
    change orbit (origin z) 1=425+12288*z at H
    rw [H]; unfold origin; omega
  · have H := meet_sound ⟨283,8192⟩ 2 ⟨638,18432⟩ 0 (by decide +kernel) z
    change orbit (origin z) 2=638+18432*z at H
    rw [H]; unfold origin; omega
  · have H := meet_sound ⟨283,8192⟩ 3 ⟨319,9216⟩ 0 (by decide +kernel) z
    change orbit (origin z) 3=319+9216*z at H
    rw [H]; unfold origin; omega
  · have H := meet_sound ⟨283,8192⟩ 4 ⟨479,13824⟩ 0 (by decide +kernel) z
    change orbit (origin z) 4=479+13824*z at H
    rw [H]; unfold origin; omega
  · have H := meet_sound ⟨283,8192⟩ 5 ⟨719,20736⟩ 0 (by decide +kernel) z
    change orbit (origin z) 5=719+20736*z at H
    rw [H]; unfold origin; omega
  · have H := meet_sound ⟨283,8192⟩ 6 ⟨1079,31104⟩ 0 (by decide +kernel) z
    change orbit (origin z) 6=1079+31104*z at H
    rw [H]; unfold origin; omega
  · have H := meet_sound ⟨283,8192⟩ 7 ⟨1619,46656⟩ 0 (by decide +kernel) z
    change orbit (origin z) 7=1619+46656*z at H
    rw [H]; unfold origin; omega
  · have H := meet_sound ⟨283,8192⟩ 8 ⟨2429,69984⟩ 0 (by decide +kernel) z
    change orbit (origin z) 8=2429+69984*z at H
    rw [H]; unfold origin; omega
  · have H := meet_sound ⟨283,8192⟩ 9 ⟨3644,104976⟩ 0 (by decide +kernel) z
    change orbit (origin z) 9=3644+104976*z at H
    rw [H]; unfold origin; omega
  · have H := meet_sound ⟨283,8192⟩ 10 ⟨1822,52488⟩ 0 (by decide +kernel) z
    change orbit (origin z) 10=1822+52488*z at H
    rw [H]; unfold origin; omega
  · have H := meet_sound ⟨283,8192⟩ 11 ⟨911,26244⟩ 0 (by decide +kernel) z
    change orbit (origin z) 11=911+26244*z at H
    rw [H]; unfold origin; omega
  · have H := meet_sound ⟨283,8192⟩ 12 ⟨1367,39366⟩ 0 (by decide +kernel) z
    change orbit (origin z) 12=1367+39366*z at H
    rw [H]; unfold origin; omega
  · have H := meet_sound ⟨283,8192⟩ 13 ⟨2051,59049⟩ 0 (by decide +kernel) z
    change orbit (origin z) 13=2051+59049*z at H
    rw [H]; unfold origin; omega

def slope (h : Nat) := 3^h*531441
-- Physical parameter t varies with an odd slope at every CRT height.
theorem affineEven (h t : Nat) : evenA h t=evenA h 0+slope h*t := by
  have hd : D h 14 t=D h 14 0+(177147*64)*t := by unfold D;omega
  have hb : evenB h t=evenB h 0+64*(3^h*177147*t) := by
    unfold evenB
    rw [hd,Nat.mul_add]
    rw [show 3^h*(177147*64*t)=64*(3^h*177147*t) by ac_rfl]
    omega
  unfold evenA slope
  rw [hb]
  have e : (evenB h 0+64*(3^h*177147*t))/64=evenB h 0/64+3^h*177147*t := by omega
  rw [e,Nat.mul_add,show 3*(3^h*177147*t)=3^h*531441*t by calc
    _ = 3^h*(3*177147)*t := by ac_rfl
    _ = _ := rfl]
  omega

def inv (h : Nat) := 2731^h*(2731^12)
private theorem invPow (h : Nat) : (3^h*2731^h)%8192=1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.pow_succ,Nat.pow_succ,
        show 3^h*3*(2731^h*2731)=(3^h*2731^h)*(3*2731) by ac_rfl,Nat.mul_mod,ih]
theorem invSlope (h : Nat) : (slope h*inv h)%8192=1 := by
  unfold slope inv
  rw [show 3^h*531441*(2731^h*2731^12)=(3^h*2731^h)*(531441*2731^12) by ac_rfl,
    Nat.mul_mod,invPow]

def bias (h : Nat) := 8192+283-(evenA h 0%8192)
def t0 (h : Nat) := (bias h*inv h)%8192

private theorem biasSum (r : Nat) (hr : r<8192) : (r+((8192+283-r)%8192))%8192=283 := by omega
theorem sourceMod (h t : Nat) : evenA h (t0 h+8192*t)%8192=283 := by
  rw [affineEven,Nat.mul_add,← Nat.add_assoc,show slope h*(8192*t)=8192*(slope h*t) by ac_rfl,Nat.add_mul_mod_self_left]
  have ht : (slope h*t0 h)%8192=bias h%8192 := by
    unfold t0
    rw [Nat.mul_mod_mod,show slope h*(bias h*inv h)=bias h*(slope h*inv h) by ac_rfl,
        Nat.mul_mod,invSlope]
    simp
  rw [Nat.add_mod,ht]
  exact biasSum (evenA h 0%8192) (Nat.mod_lt _ (by decide))

theorem liftAll (h t : Nat) :
    ∃ z, evenA h (t0 h+8192*t)=origin z ∧
      (Transfer (TailH200TernaryZeroOne.last.at (2*TailH200ZeroCRTV2.J h 14 (t0 h+8192*t))) ↔
        (Converges (upperSource z) → Converges (lower z))) := by
  let v := t0 h+8192*t
  let z := evenA h v/8192
  have H : evenA h v%8192=283 := sourceMod h t
  have split (n : Nat) (hm : n%8192=283) : n=origin (n/8192) := by unfold origin;omega
  have e : evenA h v=origin z := split _ H
  have P : Port (evenA h v) ↔ Port (origin z) := by rw [← e]
  exact ⟨z,e,(TailH200Common27Minus7V2.complementPort h v).trans (P.trans (portGap12 z))⟩
end TailH200Gap12FrontierV2
