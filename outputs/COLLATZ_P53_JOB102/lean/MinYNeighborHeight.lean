import MinYNeighborTransition
namespace MinYNeighborHeight
open MinYWeight1075 MinYNeighborTransition
theorem run (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (h v : Nat) (V : 0<v) :
    Neighbor C (1+4^h*v) ↔ Neighbor C (1+3^h*v) := by
  induction h generalizing v with
  | zero => simp
  | succ h ih =>
    have P := (descend C I (4^h*v) (Nat.mul_pos (Nat.pow_pos (by decide)) V)).1
    have H := ih (3*v) (by omega)
    rw [show 1+4^(h+1)*v=4*(4^h*v)+1 by rw [Nat.pow_succ']; simp only [Nat.mul_assoc]; omega]
    rw [show 1+3^(h+1)*v=1+3^h*(3*v) by rw [Nat.pow_succ];ac_rfl]
    exact P.trans (by rwa [show 3*(4^h*v)+1=1+4^h*(3*v) by ac_rfl])
theorem directHeight (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (h v : Nat) (V : 0<v)
    (H : (3^h*v)%8=3) : Neighbor C (1+4^h*v) := by
  apply (run C I h v V).mpr
  let k := (1+3^h*v)/4
  have E : 1+3^h*v=4*k := by dsimp [k]; omega
  have O : k%2=1 := by omega
  rw [E]
  exact direct C I k O
theorem decompose (n : Nat) (N : 0<n) :
    ∃ h v, 0<v ∧ v%4≠0 ∧ n=4^h*v := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases D : n%4=0
    · obtain ⟨h,v,V,T,E⟩:=ih (n/4) (by omega) (by omega)
      refine ⟨h+1,v,V,T,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc,←E]
      omega
    · exact ⟨0,n,N,D,by simp⟩
theorem adaptive (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (n : Nat) (N : 1<n) :
    ∃ h v, 0<v ∧ v%4≠0 ∧ n=1+4^h*v ∧
      (Neighbor C n ↔ Neighbor C (1+3^h*v)) := by
  obtain ⟨h,v,V,T,E⟩:=decompose (n-1) (by omega)
  have H : n=1+4^h*v := by omega
  exact ⟨h,v,V,T,H,H ▸ run C I h v V⟩
end MinYNeighborHeight
