import RedV45Realization
import RedV45Congruence
import RedV43Height
namespace RedV45
set_option maxHeartbeats 1500000
open AdaptiveOddRun
theorem secondHeight (k d c a b e f : Nat) (hc:0<c) (hb:b%2=1)
    (R:∀ t : Nat, e+f*t+c=3^d*(a+b*t)) :
    ∃ n r : Nat, r<2^(n+k+6) ∧ ∀ t : Nat,
      TerrasClock.orbit (a+b*(r+2^(n+k+6)*t)) (n+k+6) =
      TerrasClock.orbit (e+f*(r+2^(n+k+6)*t)) (n+k+6) := by
  obtain ⟨n,r,A,B,hr,hB,H⟩:=reachProgression d c a b e f hc hb R
  let p:=3^(k+3)%4
  have hp:p=1 ∨ p=3 := by
    have Q : 3^(k+3)%2=1 := by rw [Nat.pow_mod];simp
    have E : (3^(k+3)%4)%2=3^(k+3)%2 := Nat.mod_mod_of_dvd _ (by decide)
    dsimp [p];omega
  let S:=2^(k+4)
  have hs:2≤S := by
    dsimp [S]
    rw [show k+4=1+(k+3) by omega,Nat.pow_add]
    have := Nat.pow_pos (a:=2) (n:=k+3) (by decide)
    omega
  have pow : 2^(k+6)=4*S := by dsimp [S];rw [show k+6=2+(k+4) by omega,Nat.pow_add]
  let T:=S*p-2
  have hT:T<2^(k+6) := by
    rw [pow];dsimp [T]
    rcases hp with h|h <;> rw [h] <;> omega
  obtain ⟨z,q,hz,Z⟩:=solve (k+6) A B T hB hT
  refine ⟨n,r+2^n*z,?_,?_⟩
  · rw [show n+k+6=n+(k+6) by omega,Nat.pow_add]
    have W:=Nat.mul_lt_mul_of_pos_left hz (Nat.pow_pos (by decide : 0<2) : 0<2^n)
    have E : 2^n*(z+1)≤2^n*2^(k+6) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add,Nat.mul_one] at E
    omega
  · intro t
    let u:=p+4*(q+B*t)
    have hu:0<u := by dsimp [u];omega
    have hphase:(3^(k+3)*u)%4=1 := by
      have E:u%4=p := by dsimp [u];omega
      rw [Nat.mul_mod,E]
      change (p*p)%4=1
      rcases hp with h|h <;> simp [h]
    have E : r+2^n*z+2^(n+k+6)*t=r+2^n*(z+2^(k+6)*t) := by
      rw [show n+k+6=n+(k+6) by omega,Nat.pow_add,Nat.mul_add]
      ac_rfl
    have L : A+B*(z+2^(k+6)*t)=RedV43Height.A k u := by
      rw [Nat.mul_add,←Nat.add_assoc,Z,pow]
      unfold RedV43Height.A
      change T+4*S*q+B*(4*S*t)=S*u-2
      have SP:2≤S*p := by rcases hp with h|h <;> rw [h] <;> omega
      have W : S*u=S*p+(4*S*q+B*(4*S*t)) := by
        dsimp [u];simp only [Nat.mul_add];ac_rfl
      dsimp [T];omega
    rw [E,show n+k+6=n+(k+6) by omega,←matchOrbit,←matchOrbit,
      add (a+b*(r+2^n*(z+2^(k+6)*t))) n (k+6),
      add (e+f*(r+2^n*(z+2^(k+6)*t))) n (k+6),
      (H _).1,L]
    have RR :=(H (z+2^(k+6)*t)).2
    rw [L] at RR
    have RR' : orbit (e+f*(r+2^n*(z+2^(k+6)*t))) n=3*RedV43Height.A k u-2 := by omega
    rw [RR',matchOrbit,matchOrbit]
    exact RedV43Height.meet k u hu hphase
#print axioms secondHeight
end RedV45
