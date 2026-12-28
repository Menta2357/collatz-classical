import MinYRec167NoShort
namespace MinYRecCommonNoShort
open WMinPhysicalReuseCore WMinNormalizedRegionCore MinYRec167NoShort
def e : Prog := ⟨21858,65536⟩
theorem check : ∀ k : Fin 17, checked e k=true := by decide +kernel
theorem noShort (k t : Nat) (hk : k≤16) :
    iter k (e.at t)≠iter k (Hi (e.at t)) ∧
    (0<k → Hi (iter k (e.at t))≠iter k (Hi (e.at t))) :=
  checkedSound e (by decide) k t (check ⟨k,by omega⟩)
theorem divisible (p h v : Nat) (H : 3≤h) (N : 27+81*p=4^h*v) :
    64 ∣ (27+81*p) := by
  refine ⟨4^(h-3)*v,?_⟩
  rw [N]
  have P : 4^h=64*4^(h-3) := by
    calc
      4^h = 4^(3+(h-3)) := by congr 1; omega
      _ = 64*4^(h-3) := by rw [Nat.pow_add]
  rw [P,Nat.mul_assoc]
theorem commonNoShort (p h v j : Nat) (H : 3≤h) (N : 27+81*p=4^h*v) (hk : j≤16) :
    let a := 2*(49+64*(2+8*p))
    iter j a≠iter j (Hi a) ∧ (0<j → Hi (iter j a)≠iter j (Hi a)) := by
  obtain ⟨q,E⟩ := divisible p h v H N
  have P : p%64=21 := by omega
  have A : 2*(49+64*(2+8*p))=e.at (p/64) := by simp only [e,Prog.at]; omega
  rw [A]
  exact noShort j (p/64) hk
end MinYRecCommonNoShort
