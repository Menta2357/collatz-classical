import J22Rest28W354Union222
import Frontier512OddRun
namespace J22Rest28W354Reverse3
open CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
theorem run_eq (h n : Nat) : Frontier512OddRun.run h n=orbit n h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change Frontier512OddRun.F (Frontier512OddRun.run h n)=shortcut (orbit n h)
    rw [ih]
    unfold Frontier512OddRun.F shortcut
    by_cases he : orbit n h%2=0
    · simp [he]
    · have h1 : orbit n h%2=1 := by omega
      simp [he,h1]
theorem oddRun (h u : Nat) (hu : 0<u) :
    orbit (2^h*u-1) h = 3^h*u-1 := by
  induction h generalizing u with
  | zero => simp [orbit]
  | succ h ih =>
    have hp : 0<2^h*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    have hform : 2^(h+1)*u=2*(2^h*u) := by
      simp [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    have hm : 2^h*(3*u)=3*(2^h*u) := by
      simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    have hs : shortcut (2^(h+1)*u-1)=2^h*(3*u)-1 := by
      rw [hform,hm]
      unfold shortcut
      rw [if_pos (by omega : (2*(2^h*u)-1)%2=1)]
      omega
    calc
      orbit (2^(h+1)*u-1) (h+1) = orbit (2^(h+1)*u-1) (1+h) := by rw [Nat.add_comm h 1]
      _ = orbit (orbit (2^(h+1)*u-1) 1) h := orbit_add _ _ _
      _ = orbit (2^h*(3*u)-1) h := by rw [show orbit (2^(h+1)*u-1) 1=shortcut (2^(h+1)*u-1) by rfl,hs]
      _ = 3^h*(3*u)-1 := ih (3*u) (by omega)
      _ = 3^(h+1)*u-1 := by rw [Nat.pow_succ,Nat.mul_assoc]
theorem adaptive (h u : Nat) (hu : 0<u) (hm : (3^h*u)%4=3) :
    orbit (3*(2^h*u-1)+2) (h+2)=orbit (2^h*u-1) (h+2) := by
  have p : 0<2^h*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have p3 : 0<3^h*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have he : 3*(2^h*u-1)+2=2^h*(3*u)-1 := by
    rw [show 2^h*(3*u)=3*(2^h*u) by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]]
    omega
  have ex : orbit (3*(2^h*u-1)+2) h=3*(3^h*u-1)+2 := by
    rw [he,oddRun h (3*u) (by omega)]
    rw [show 3^h*(3*u)=3*(3^h*u) by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]]
    omega
  rw [orbit_add,orbit_add,ex,oddRun h u hu]
  have hx := Frontier512OddRun.direct_exit (3^h*u-1) (by omega)
  change Frontier512OddRun.run 2 (Frontier512OddRun.G (3^h*u-1))=Frontier512OddRun.run 2 (3^h*u-1) at hx
  rw [run_eq,run_eq] at hx
  exact hx

def m (t : Nat) := 7030395584520593674775+8862938119652501095929*t
def leaf (t : Nat) := 280898646564329600408505+354117672677668838178816*t
theorem pay (t h u : Nat) (hu : 0<u) (hm : m t+1=2^h*u) (exit : (3^h*u)%4=3) :
    Transfer (leaf t) := by
  have Hx := meet_sound (xp ⟨280898646564329600408505,354117672677668838178816⟩) 18
    ⟨21091186753561781024327,26588814358957503287787⟩ 0 (by decide +kernel) t
  have Hy := meet_sound (yp ⟨280898646564329600408505,354117672677668838178816⟩) 18
    ⟨7030395584520593674775,8862938119652501095929⟩ 0 (by decide +kernel) t
  rw [xp_at] at Hx
  rw [yp_at] at Hy
  change orbit (X (leaf t)) 18=21091186753561781024327+26588814358957503287787*t at Hx
  change orbit (Y (leaf t)) 18=m t at Hy
  have hx : orbit (X (leaf t)) 18=3*m t+2 := by rw [Hx]; unfold m; omega
  have ht : m t=2^h*u-1 := by omega
  have eq := adaptive h u hu exit
  rw [←ht] at eq
  intro conv
  have cv := (converges_shift (X (leaf t)) 18).mpr conv
  rw [hx] at cv
  have cv2 := (converges_shift (3*m t+2) (h+2)).mpr cv
  rw [eq] at cv2
  have cv3 := (converges_shift (m t) (h+2)).mp cv2
  rw [←Hy] at cv3
  exact (converges_shift (Y (leaf t)) 18).mp cv3
end J22Rest28W354Reverse3
