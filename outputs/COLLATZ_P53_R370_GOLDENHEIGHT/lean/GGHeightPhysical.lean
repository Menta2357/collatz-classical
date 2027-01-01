import GGHeightCRT
import Phase85UnweightedCore
namespace GGHeight
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem powOdd (n : Nat) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem unitOdd {m u : Nat} (h : (3^m*u)%256=129) : u%2=1 := by
  have E : (3^m*u)%2=1 := by omega
  rw [Nat.mul_mod,powOdd,Nat.one_mul,Nat.mod_mod] at E
  exact E

theorem pref12 (s : Nat) :
    orbit (X (idx s)) 12=3523+6561*s ∧ orbit (Y (idx s)) 12=3521+6561*s := by
  have x := meet_sound (xp ⟨2197,4096⟩) 12 ⟨3523,6561⟩ 0 (by decide +kernel) s
  have y := meet_sound (yp ⟨2197,4096⟩) 12 ⟨3521,6561⟩ 0 (by decide +kernel) s
  rw [xp_at] at x
  rw [yp_at] at y
  exact ⟨x,y⟩

theorem phase20 {m s u : Nat} (hm : 366≤m) (E : 3524+6561*s=2^m*u) :
    idx s%1048576=772245 := by
  have D : 256 ∣ 3524+6561*s := by
    rw [E]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (show 8≤m by omega)) _
  have H := Nat.mod_eq_zero_of_dvd D
  have R : s%256=188 := by
    have q : Nat.ModEq 256 (3524+6561*s) (3524+6561*188) :=
      H.trans (by decide)
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 256 6561=1) (Nat.ModEq.add_left_cancel' _ q)
  unfold idx
  omega

theorem centers {m s u : Nat} (hm : 366≤m) (E : 3524+6561*s=2^m*u) :
    orbit (X (idx s)) 15+1=2^(m-3)*(27*u) ∧
    orbit (Y (idx s)) 15+1=2^(m-3)*(3*u) := by
  let w := 2^(m-3)*u-1
  have h : 3524+6561*s=8*(2^(m-3)*u) := by
    rw [E,show 2^m=2^3*2^(m-3) by rw [←Nat.pow_add,show 3+(m-3)=m by omega],Nat.mul_assoc]; rfl
  have x := meet_sound ⟨7,8⟩ 3 ⟨26,27⟩ 0 (by decide +kernel) w
  have y := meet_sound ⟨5,8⟩ 3 ⟨2,3⟩ 0 (by decide +kernel) w
  change orbit (7+8*w) 3=26+27*w at x
  change orbit (5+8*w) 3=2+3*w at y
  rw [show (15:Nat)=12+3 by decide,orbit_add,orbit_add (Y (idx s)),(pref12 s).1,(pref12 s).2,
      show 3523+6561*s=7+8*w by unfold w; omega,
      show 3521+6561*s=5+8*w by unfold w; omega,x,y,
      Nat.mul_left_comm _ 27 u,Nat.mul_left_comm _ 3 u]
  unfold w
  omega

private theorem run (x a N : Nat) (ha : orbit x 15+1=2^N*a) (r : Nat) (hr : r≤N) :
    orbit x (15+r)+1=2^(N-r)*3^r*a := by
  induction r with
  | zero => simpa using ha
  | succ r ih =>
    have H := ih (by omega)
    rw [show N-r=N-(r+1)+1 by omega,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 2] at H
    rw [←Nat.mul_assoc (2^(N-(r+1))) (3^r) a] at H
    have e : orbit x (15+r)%2=1 := by omega
    rw [show 15+(r+1)=15+r+1 by omega,orbit,TerrasClock.shortcut,if_pos e,Nat.pow_succ 3,
      ←Nat.mul_assoc, Nat.mul_right_comm _ 3 a]
    omega

theorem cuts {m s u : Nat} (hm : 366≤m) (E : 3524+6561*s=2^m*u)
    (r : Nat) (hr : r≤m-3) :
    orbit (X (idx s)) (15+r)+1=2^(m-3-r)*3^(r+3)*u ∧
    orbit (Y (idx s)) (15+r)+1=2^(m-3-r)*3^(r+1)*u := by
  rw [run _ _ _ (centers hm E).1 r hr,run _ _ _ (centers hm E).2 r hr,Nat.pow_add 3 r 3,Nat.pow_add 3 r 1]
  constructor <;> ring

theorem physical {m s u : Nat} (hm : 366≤m) (E : 3524+6561*s=2^m*u)
    (g : (3^m*u)%256=129) :
    orbit (X (idx s)) (m+20)=20+27*(3^(m-2)*u/256) ∧
    orbit (Y (idx s)) (m+20)=20+27*(3^(m-2)*u/256) := by
  let V := 3^(m-2)*u
  have eq : 3^m*u=9*V := by
    unfold V
    rw [show 3^m=3^2*3^(m-2) by rw [←Nat.pow_add,show 2+(m-2)=m by omega],Nat.mul_assoc]; rfl
  rw [eq] at g
  have H : V%256=185 := by
    have q : Nat.ModEq 256 (9*V) (9*185) := g.trans (by decide)
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 256 9=1) q
  obtain ⟨hx,hy⟩ := cuts hm E (m-3) (by omega)
  rw [Nat.sub_self,Nat.pow_zero,Nat.one_mul,show m-3+3=m by omega,eq] at hx
  rw [Nat.sub_self,Nat.pow_zero,Nat.one_mul,show m-3+1=m-2 by omega] at hy
  change orbit _ _+1=V at hy
  have L := meet_sound ⟨1664,2304⟩ 8 ⟨20,27⟩ 0 (by decide +kernel) (V/256)
  have R := meet_sound ⟨184,256⟩ 8 ⟨20,27⟩ 0 (by decide +kernel) (V/256)
  rw [show m+20=15+(m-3)+8 by omega,orbit_add,orbit_add (Y (idx s)),
    show orbit (X (idx s)) (15+(m-3))=1664+2304*(V/256) by omega,
    show orbit (Y (idx s)) (15+(m-3))=184+256*(V/256) by omega]
  exact ⟨L,R⟩

theorem meet (m t : Nat) (hm : 366≤m) :
    orbit (X (I m t)) (m+20)=orbit (Y (I m t)) (m+20) := by
  obtain ⟨_,E,g⟩ := raw m t
  exact (physical hm E g).1.trans (physical hm E g).2.symm

theorem transfer (m t : Nat) (hm : 366≤m) : Transfer (I m t) := by
  intro hx
  have h := (converges_shift _ (m+20)).mpr hx
  rw [meet m t hm] at h
  exact (converges_shift _ _).mp h
end GGHeight
