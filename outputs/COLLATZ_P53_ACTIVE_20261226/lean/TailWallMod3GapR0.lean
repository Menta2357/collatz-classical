import TailWallMod3Return
import TailH200ZeroDyadic
namespace TailWallMod3GapR0
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522 NewDown)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def a (t : Nat) := 2+3072*t
def i (t : Nat) := 729*t
def s (t : Nat) := 2+729*t
theorem physical (t : Nat) :
    orbit (3*a t+2) 10=s t ∧ orbit (27*a t+20) 10=27*i t+20 := by
  constructor
  · have H := meet_sound ⟨8,9216⟩ 10 ⟨2,729⟩ 0 (by decide +kernel) t
    dsimp only [Prog.at] at H
    rw [show 3*a t+2=8+9216*t by unfold a;omega]
    exact H
  · have H := meet_sound ⟨74,82944⟩ 10 ⟨20,19683⟩ 0 (by decide +kernel) t
    dsimp only [Prog.at] at H
    rw [show 27*a t+20=74+82944*t by unfold a;omega,
      show 27*i t+20=20+19683*t by unfold i;omega]
    exact H

theorem rawEven (n : Nat) (he : n%2=0) : newRank n≤2*n+1 := by
  have E : n=0+2*(n/2) := by omega
  have H := AutoRank.upper weights522 0 2 (n/2)
  have W : AutoRank.high weights522 0 2=1 := by decide +kernel
  rw [W,←E] at H
  unfold newRank AutoRank.rank
  exact Nat.le_trans (Nat.mul_le_mul_right _ H) (by simp)

theorem lowerRank (t : Nat) (ht : t%2=0) : newRank (i t)<newRank (a t) := by
  have H := rawEven (i t) (by unfold i;omega)
  have L := Nat.mul_le_mul_right (2*a t+1)
    (AutoRank.baseBound (fun g => decide (a t%g.m=g.r)) weights522)
  have lo : 2*a t+1≤newRank (a t) := by
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using L
  exact Nat.lt_of_le_of_lt H (Nat.lt_of_lt_of_le (by unfold i a;omega) lo)

theorem bridge (t : Nat) (pay : Transfer (i t))
    (cross : Converges (s t)→Converges (3*s t-4)) : Transfer (a t) := by
  intro hx
  obtain ⟨L,R⟩ := physical t
  have h := (converges_shift (3*a t+2) 10).mpr hx
  rw [L] at h
  have J := cross h
  have eq : 3*s t-4=3*i t+2 := by unfold s i;omega
  rw [eq] at J
  have Y := pay J
  change Converges (27*i t+20) at Y
  exact (converges_shift (27*a t+20) 10).mp (by rwa [R])

theorem directForward (h d : Nat) (guard : (2+3^h*(729*d))%64=12) :
    Converges (s (4^h*d))→Converges (3*s (4^h*d)-4) := by
  have e : s (4^h*d)=2+4^h*(729*d) := by unfold s;rw [show 729*(4^h*d)=4^h*(729*d) by ac_rfl]
  obtain ⟨L,R⟩ := TailH200ZeroDyadic.jump h (729*d)
  have z : 2+3^h*(729*d)=12+64*((2+3^h*(729*d))/64) := by omega
  let q := (2+3^h*(729*d))/64
  have M := shift_meet ⟨12,64⟩ 6 ⟨32,192⟩ 6 (by decide +kernel) q
  dsimp only [Prog.at] at M
  intro hx
  rw [e] at hx ⊢
  have H := (converges_shift (2+4^h*(729*d)) (2*h)).mpr hx
  rw [L,z] at H
  have H' := M H
  have eq : 3*(2+3^h*(729*d))-4=32+192*q := by change 2+3^h*(729*d)=12+64*q at z;omega
  rw [←eq] at H'
  exact (converges_shift _ (2*h)).mp (by rwa [R])

def d0 (h : Nat) := (10*43^(h+6))%64
def arg (h v : Nat) := 4^h*(d0 h+64*v)
private theorem inv3 (n : Nat) : (3^n*43^n)%64=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,
      show 3^n*3*(43^n*43)=(3^n*43^n)*(3*43) by ac_rfl,Nat.mul_mod,ih]
theorem guard (h v : Nat) : (2+3^h*(729*(d0 h+64*v)))%64=12 := by
  have E : 3^h*729=3^(h+6) := by rw [Nat.pow_add]
  rw [←Nat.mul_assoc,E,Nat.mul_add,←Nat.add_assoc,show 3^(h+6)*(64*v)=64*(3^(h+6)*v) by ac_rfl,Nat.add_mul_mod_self_left]
  have H : (3^(h+6)*d0 h)%64=10 := by
    unfold d0
    rw [Nat.mul_mod_mod,show 3^(h+6)*(10*43^(h+6))=10*(3^(h+6)*43^(h+6)) by ac_rfl,Nat.mul_mod,inv3]
  rw [Nat.add_mod,H]
theorem d0mod4 (h : Nat) : d0 h%4=2 := by
  unfold d0
  rw [Nat.mod_mod_of_dvd _ (by decide : 4∣64),Nat.mul_mod]
  have H : (43:Nat)^(h+6)%2=1 := by rw [Nat.pow_mod];simp
  have h1 : (43:Nat)^(h+6)%4=1 ∨ (43:Nat)^(h+6)%4=3 := by omega
  rcases h1 with h1|h1 <;> rw [h1] <;> decide

theorem family (h v : Nat) (all : ∀ n, newRank n<newRank (a (arg h v))→Transfer n) :
    Transfer (a (arg h v)) := by
  have hm := d0mod4 h
  have ev : (d0 h+64*v)%2=0 := by omega
  have he : arg h v%2=0 := by unfold arg;rw [Nat.mul_mod,ev,Nat.mul_zero,Nat.zero_mod]
  apply bridge (arg h v) (all _ (lowerRank _ he))
  exact directForward h (d0 h+64*v) (guard h v)
end TailWallMod3GapR0
