import TailTerminalReverseTwoRouter
namespace TailTerminalAdaptiveTwoOdd
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem oddThenHalves (n h z : Nat) (odd : n%2=1) (hp : 0<h)
    (eq : 3*n+1=2^h*z) : orbit n h=z := by
  let v := n/2
  have en : n=1+2*v := by unfold v; omega
  have e : orbit n 1=2+3*v := by
    rw [en]
    exact meet_sound ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) v
  have hEq : h=1+(h-1) := by omega
  have eq2 : 2^h*z=2*(2^(h-1)*z) := by
    calc
      2^h*z=2^(1+(h-1))*z := congrArg (fun i : Nat => 2^i*z) hEq
      _=2*(2^(h-1)*z) := by rw [Nat.pow_add,Nat.pow_one,Nat.mul_assoc]
  have EZ : 2+3*v=2^(h-1)*z := by omega
  calc
    orbit n h=orbit n (1+(h-1)) := congrArg (orbit n) hEq
    _=orbit (orbit n 1) (h-1) := by rw [orbit_add]
    _=z := by rw [e,EZ,(A1563P28Chain119.halves (h-1) z).1]

theorem twoOddY (j z y h N : Nat) (jo : j%2=1) (zo : z%2=1)
    (hp : 0<h) (Np : 0<N)
    (first : 81*j+61=2^h*z) (second : 3*z+1=2^N*y) :
    orbit (27*j+20) (h+N)=y := by
  have o : (27*j+20)%2=1 := by omega
  have e : 3*(27*j+20)+1=2^h*z := by omega
  rw [orbit_add,oddThenHalves _ _ _ o hp e,oddThenHalves _ _ _ zo Np second]

theorem pricedCutBound (j z y h N B : Nat) (hp : 0<h)
    (price : 2*j+1≤B)
    (first : 81*j+61=2^h*z) (second : 3*z+1=2^N*y) :
    2*(2^N*y)≤3*(81*((B-1)/2)+61)+2 := by
  have p : 2≤2^h := by
    have L := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤h by omega)
    exact L
  have le := Nat.mul_le_mul_right z p
  have J : j≤(B-1)/2 := by omega
  omega

theorem q7repair :
    orbit (27*83+20) (7+3)=20 ∧ orbit 7 5=20 ∧ 2*83+1≤1024*(2*7+1) := by
  exact ⟨twoOddY 83 53 20 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),by decide +kernel,by decide⟩
#print axioms twoOddY
#print axioms pricedCutBound
#print axioms q7repair
end TailTerminalAdaptiveTwoOdd
