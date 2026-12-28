import Portable167HeightFree

namespace Portable167HeightFreeAdmission
open PortableCollatz Portable167HeightFree
set_option maxHeartbeats 150000

def ingressX (w : Nat) := 179181935416158198969313 + 2153693963075557766310747 * w
def origin (w : Nat) := 277095794924720633642972181735591 + 3330578717865425254530368975929344 * w

theorem leafAForm {v w : Nat} (E : x.at v = ingressX w) :
    A.at v = 125257251407288999761631882707 + 1505541200683944040244705230848 * w := by
  have H (t : Nat) : 3 * A.at t + 1242759 = 2097152 * (x.at t + 2) := by
    simp only [A, x, Prog.at, Nat.mul_add, Nat.mul_assoc]
    omega
  have K (t : Nat) :
      2097152 * (ingressX t + 2) =
        3 * (125257251407288999761631882707 + 1505541200683944040244705230848 * t) + 1242759 := by
    simp only [ingressX, Nat.mul_add, Nat.mul_assoc]
    omega
  have L := H v
  rw [E, K] at L
  omega

theorem residueA {v w : Nat} (E : x.at v = ingressX w) :
    A.at v % 55296 = 24019 := by
  rw [leafAForm E, Nat.add_mod, Nat.mul_mod]
  rw [show 125257251407288999761631882707%55296=24019 by decide +kernel,
      show 1505541200683944040244705230848%55296=0 by decide +kernel]
  simp

theorem residueB (v : Nat) : B.at v % 55296 = 55293 := by
  simp only [B, Prog.at]
  rw [Nat.add_mod, Nat.mul_mod]
  rw [show 11040831282674265356778576872507013364110186255592557197727741%55296=55293 by decide +kernel,
      show 11040831282674265356778576872507013364110186255592557197727744%55296=0 by decide +kernel]
  simp

theorem rankA {v w : Nat} (E : x.at v = ingressX w) :
    4096 * (2 * A.at v + 1) < 729 * (2 * origin w + 1) := by
  rw [leafAForm E]
  unfold origin
  omega

theorem rankB {v w : Nat} (E : x.at v = ingressX w) :
    4096 * (2 * B.at v + 1) < 729 * (2 * origin w + 1) := by
  have H := rankA E
  simp only [A, B, Prog.at] at H ⊢
  omega

#print axioms residueA
#print axioms residueB
#print axioms rankA
#print axioms rankB
end Portable167HeightFreeAdmission
