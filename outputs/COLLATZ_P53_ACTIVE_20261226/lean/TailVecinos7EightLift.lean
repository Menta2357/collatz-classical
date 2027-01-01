import TailVecinos7EvenLift
namespace TailVecinos7EightLift
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
private theorem odd3 (h : Nat) : (3:Nat)^h%2=1 := by rw [Nat.pow_mod]; simp
theorem terminal8 (h : Nat) :
    ∃ v, v<2^(2*h+8) ∧ v%8=2 ∧
      ∀ S : Nat, S%2^(2*h+8)=v → ∃ k, orbit (9*S-10) k=orbit S k := by
  let H := (4:Nat)^h
  let M := (2:Nat)^(2*h+8)
  have f : M=256*H := by
    unfold M H
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_comm]
  have H4 : 0<H := Nat.pow_pos (by decide)
  obtain ⟨alpha,ha,E⟩ := DyadicSelector.existsAffine 0 (3^(h+1)) 10 6 (odd3 (h+1))
  have E' : (3^(h+1)*alpha)%64=10 := by simpa using E
  have ae : alpha%2=0 := by
    have e := congrArg (fun z : Nat => z%2) E'
    change ((3^(h+1)*alpha)%64)%2=10%2 at e
    rw [Nat.mod_mod_of_dvd _ (by decide : 2∣64),Nat.mul_mod,odd3] at e
    simpa using e
  let v := 2+4*(H*alpha)
  have hv : v<M := by
    have B : H*(alpha+1)≤H*64 := Nat.mul_le_mul_left H (by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm H 64] at B
    unfold v
    rw [f]
    omega
  have vh : v%8=2 := by
    unfold v
    rw [show 4*(H*alpha)=8*(H*(alpha/2)) by
      calc
        4*(H*alpha) = 4*(H*(2*(alpha/2))) := congrArg (fun x : Nat => 4*(H*x)) (by omega)
        _ = (4*2)*(H*(alpha/2)) := by ac_rfl
        _ = 8*(H*(alpha/2)) := rfl]
    rw [Nat.add_mul_mod_self_left]
  refine ⟨v,hv,vh,?_⟩
  intro S hs
  change S%M=v at hs
  let c := S/M
  let d := alpha+64*c
  have ed : S=2+4*(H*d) := by
    have Q := Nat.mod_add_div S M
    rw [hs] at Q
    change v+M*c=S at Q
    rw [←Q,f]
    unfold v d
    rw [Nat.mul_add,Nat.mul_add,←Nat.add_assoc]
    congr 1
    rw [show 4*(H*(64*c))=(256*H)*c by
      change 4*(H*(64*c))=((4*64)*H)*c
      ac_rfl]
  have eg : (3^(h+1)*d)%64=10 := by
    unfold d
    rw [Nat.mul_add,show 3^(h+1)*(64*c)=64*(3^(h+1)*c) by ac_rfl,Nat.add_mul_mod_self_left]
    exact E'
  have Q : 3^(h+1)*d=10+64*(3^(h+1)*d/64) := by
    have ee := Nat.mod_add_div (3^(h+1)*d) 64
    rw [eg] at ee
    exact ee.symm
  refine ⟨2+2*h+6,?_⟩
  rw [ed, show 9*(2+4*(H*d))-10=8+36*(H*d) by omega]
  exact GapSixSecondZ.exit h d _ Q

theorem eightTerminal (A B h : Nat) (odd : B%2=1) :
    ∃ v, v<2^(2*h+5) ∧ ∀ u, ∃ k,
      orbit (9*(2+8*(A+B*(v+2^(2*h+5)*u)))-10) k =
      orbit (2+8*(A+B*(v+2^(2*h+5)*u))) k := by
  obtain ⟨w,hw,mod8,rule⟩ := terminal8 h
  have eightM : 2^(2*h+8)=8*2^(2*h+5) := by
    rw [show 2*h+8=(2*h+5)+3 by omega,Nat.pow_add,Nat.mul_comm]
  have we : w=2+8*(w/8) := by omega
  have half : w/8<2^(2*h+5) := by rw [eightM] at hw; omega
  obtain ⟨v,hv,eq⟩ := DyadicSelector.existsAffine A B (w/8) (2*h+5) odd
  refine ⟨v,hv,?_⟩
  intro u
  let M := 2^(2*h+5)
  let z := A+B*(v+M*u)
  let s := 2+8*z
  have small : z%M=w/8 := by
    unfold z M
    rw [Nat.mul_add,←Nat.add_assoc]
    rw [show B*(2^(2*h+5)*u)=(B*u)*2^(2*h+5) by ac_rfl,Nat.add_mul_mod_self_right]
    exact eq.trans (Nat.mod_eq_of_lt half)
  have ze : z=w/8+M*(z/M) := by
    have e := Nat.mod_add_div z M
    rw [small] at e
    exact e.symm
  have residue : s%2^(2*h+8)=w := by
    rw [eightM]
    change s%(8*M)=w
    unfold s
    rw [ze,Nat.mul_add,←Nat.add_assoc,←we,show 8*(M*(z/M))=(8*M)*(z/M) by ac_rfl,Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    unfold M
    rwa [←eightM]
  exact rule s residue

def root : Prog := ⟨501374,589824⟩
def S : Prog := ⟨401554,472392⟩
def Z : Prog := ⟨3613976,4251528⟩
theorem branch (v : Nat) (hit : ∃ k, orbit (9*S.at v-10) k=orbit (S.at v) k) : Transfer (root.at v) := by
  have x := shift_meet (xp root) 13 S 0 (by decide +kernel) v
  have y := shift_meet Z 0 (yp root) 13 (by decide +kernel) v
  rw [xp_at] at x
  rw [yp_at] at y
  have ez : Z.at v=9*S.at v-10 := by dsimp [Z,S,Prog.at]; omega
  rw [ez] at y
  obtain ⟨k,hk⟩ := hit
  intro hx
  have hm := (converges_shift (S.at v) k).mpr (x hx)
  rw [←hk] at hm
  exact y ((converges_shift (9*S.at v-10) k).mp hm)
theorem family (h : Nat) : ∃ v, v<2^(2*h+5) ∧ ∀ u, Transfer (root.at (v+2^(2*h+5)*u)) := by
  obtain ⟨v,hv,rule⟩ := eightTerminal 50194 59049 h (by decide)
  refine ⟨v,hv,?_⟩
  intro u
  apply branch
  have e : S.at (v+2^(2*h+5)*u)=2+8*(50194+59049*(v+2^(2*h+5)*u)) := by
    dsimp [S,Prog.at]; omega
  rw [e]
  exact rule u
#print axioms terminal8
#print axioms eightTerminal
#print axioms family
end TailVecinos7EightLift
