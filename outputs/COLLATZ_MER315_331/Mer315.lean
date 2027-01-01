import TerrasClock
import Mathlib.Tactic.Ring

namespace Mer315
open TerrasClock (shortcut orbit)

def val (a p n : Nat) := a + 3^p*n
def bit (a p b : Nat) := val a p b % 2
def next (a p b : Nat) := shortcut (val a p b)
def gap (H M L : Nat) : Int := (H : Int) - 3^L * (M : Int)

theorem odd3 (p : Nat) : (3:Nat)^p%2=1 := by
  induction p with
  | zero => decide
  | succ p ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem parity (a p b : Nat) : bit a p b=(a+b)%2 := by
  unfold bit val
  rw [Nat.add_mod,Nat.mul_mod,odd3,Nat.one_mul,Nat.add_mod a b]
  simp

theorem twice (x : Nat) : 2*shortcut x=3^(x%2)*x+x%2 := by
  unfold shortcut
  rcases (show x%2=0 ∨ x%2=1 by omega) with e|e <;> rw [e] <;> simp <;> omega

theorem child (a p b n : Nat) :
    shortcut (val a p (b+2*n))=val (next a p b) (p+bit a p b) n := by
  have E : val a p (b+2*n)=val a p b+2*(3^p*n) := by unfold val; ring
  have P : val a p (b+2*n)%2=bit a p b := by unfold bit; omega
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  rw [twice,P,E]
  unfold next
  change _ = 2*(shortcut (val a p b)+3^(p+bit a p b)*n)
  rw [Nat.mul_add 2,twice,Nat.pow_add]
  unfold bit
  ring

-- The two children are exactly the two allowed parity pairs, each once.
theorem fair (H M L p u v : Nat) (hu : u<2) (hv : v<2) :
    (∃! b : Nat, b<2 ∧ bit H (p+L) b=u ∧ bit M p b=v) ↔
      ((u : Int) - v)%2 = gap H M L%2 := by
  have O : (3:Int)^L = 1+2*((3^L:Nat)/2 : Nat) := by
    have h := odd3 L
    have E : (3:Nat)^L=1+2*(3^L/2) := by omega
    exact_mod_cast E
  have G : gap H M L = (H:Int)-M-2*((((3^L:Nat)/2 : Nat) : Int)*M) := by
    unfold gap
    rw [O]
    ring
  rw [G]
  simp only [parity]
  constructor
  · rintro ⟨b,⟨_,h,k⟩,_⟩
    omega
  · intro h
    refine ⟨(H+u)%2,?_,?_⟩
    · exact ⟨by omega,by omega,by omega⟩
    · rintro b ⟨_,h1,_⟩
      omega

theorem constantGap (H M L p b : Nat) :
    gap (val H (p+L) b) (val M p b) L=gap H M L := by
  unfold gap val
  push_cast
  rw [pow_add]
  ring

theorem affineStep (x y L u v l : Nat) (hx : x%2=u) (hy : y%2=v)
    (level : L+u=l+v) :
    2*gap (shortcut x) (shortcut y) l =
      3^u * gap x y L + (u:Int) - 3^l * (v:Int) := by
  have A := congrArg (fun z : Nat => (z:Int)) (twice x)
  have B := congrArg (fun z : Nat => (z:Int)) (twice y)
  rw [hx] at A
  rw [hy] at B
  push_cast at A B
  have E : (3:Int)^u*3^L=3^l*3^v := by
    rw [←pow_add,←pow_add,Nat.add_comm u L,level]
  unfold gap
  calc
    _ = 2*(shortcut x:Int)-3^l*(2*(shortcut y:Int)) := by ring
    _ = 3^u*(x:Int)+u-(3^l*3^v)*(y:Int)-3^l*v := by rw [A,B]; ring
    _ = _ := by rw [←E]; ring

-- H is first on equal slopes. A tie reached from above keeps this
-- orientation; swapping labels in a tie only negates the defect.
theorem transition (H M L p b : Nat) :
    let u := bit H (p+L) b
    let v := bit M p b
    let A := next H (p+L) b
    let B := next M p b
    (v ≤ L+u ∧ p+L+u=p+v+(L+u-v) ∧
      2*gap A B (L+u-v)=3^u*gap H M L+(u:Int)-3^(L+u-v)*(v:Int)) ∨
    (L=0 ∧ u=0 ∧ v=1 ∧ p+v=p+L+u+1 ∧ 2*gap B A 1=1-3*gap H M L) := by
  dsimp only
  by_cases e : bit M p b ≤ L+bit H (p+L) b
  · refine Or.inl ⟨e,by omega,?_⟩
    unfold next
    rw [affineStep _ _ L (bit H (p+L) b) (bit M p b) _ rfl rfl (by omega),
        constantGap]
  · have u0 : bit H (p+L) b=0 := by unfold bit at *; omega
    have v1 : bit M p b=1 := by unfold bit at *; omega
    have l0 : L=0 := by omega
    refine Or.inr ⟨l0,u0,v1,by omega,?_⟩
    subst L
    unfold next
    have G : gap (val M p b) (val H (p+0) b) 0=gap M H 0 := constantGap M H 0 p b
    rw [affineStep _ _ 0 1 0 1 v1 u0 (by decide),G]
    unfold gap
    ring

theorem tieSign (H M : Nat) : gap M H 0 = -gap H M 0 := by
  unfold gap
  ring

theorem cylinder (x : Nat → Nat) (a p j : Nat) (h : ∀ n, orbit (x n) j = val a p n)
    (b n : Nat) :
    orbit (x (b+2*n)) (j+1) = val (next a p b) (p+bit a p b) n := by
  rw [TerrasClock.orbit_succ,h,child]

theorem initial (q : Nat) : val 2 (0+2) q=9*q+2 ∧ val 0 0 q=q ∧ gap 2 0 2=2 := by
  unfold val gap
  exact ⟨by ring,by ring,by decide⟩

def drift (A B p q b : Nat) : Int :=
  ((p+bit A p b : Nat) : Int) - (q+bit B q b : Nat)

theorem balanced (A B p q : Nat) :
    drift A B p q 0 + drift A B p q 1 = 2*((p:Int)-q) := by
  unfold drift
  simp only [parity]
  omega

theorem halves (a p : Nat) :
    (bit a p 0=0 ∧ bit a p 1=1) ∨ (bit a p 0=1 ∧ bit a p 1=0) := by
  simp only [parity]
  omega

-- Low-bit cylinders: the same free parameter drives both arms.
theorem prefixOrbit (a p j r : Nat) :
    ∃ c e : Nat, ∀ n : Nat, orbit (val a p (r+2^j*n)) j = val c e n := by
  induction j generalizing r with
  | zero =>
    refine ⟨val a p r,p,fun n => ?_⟩
    rw [orbit]
    unfold val
    ring
  | succ j ih =>
    obtain ⟨c,e,h⟩ := ih r
    refine ⟨next c e 0,e+bit c e 0,fun n => ?_⟩
    rw [show r+2^(j+1)*n=r+2^j*(0+2*n) by rw [pow_succ]; ring,
        TerrasClock.orbit_succ,h,child]

theorem physicalPair (j r : Nat) :
    ∃ A B p q : Nat, ∀ n : Nat,
      orbit (r+2^j*n) j = val A p n ∧
      orbit (9*(r+2^j*n)+2) j = val B q n := by
  obtain ⟨A,p,h⟩ := prefixOrbit 0 0 j r
  obtain ⟨B,q,g⟩ := prefixOrbit 2 2 j r
  refine ⟨A,B,p,q,fun n => ?_⟩
  have f := initial (r+2^j*n)
  exact ⟨(congrArg (fun x => orbit x j) f.2.1.symm).trans (h n),
    (congrArg (fun x => orbit x j) f.1.symm).trans (g n)⟩

theorem split (n : Nat) : ∃! b : Nat, b<2 ∧ ∃ t : Nat, n=b+2*t := by
  refine ⟨n%2,⟨by omega,n/2,by omega⟩,?_⟩
  rintro b ⟨_,t,h⟩
  omega

end Mer315
