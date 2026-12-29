import NexoR370PositiveComponentUniform
namespace NexoR370PositiveComponentAdaptive
open Pruned370 Selector370Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem oddRun (h m v : Nat) (eq : v+1=2^h*m) :
    orbit v h+1=3^h*m ∧ orbit (3*v+2) h=3*orbit v h+2 := by
  induction h generalizing m v with
  | zero => simp [orbit] at *; omega
  | succ h ih =>
    rw [Nat.pow_succ, Nat.mul_assoc,show 2^h*(2*m)=2*(2^h*m) by ac_rfl] at eq
    have vo : v%2=1 := by omega
    have o2 : (3*v+2)%2=1 := by omega
    have e1 : step v+1=2^h*(3*m) := by
      unfold step
      rw [if_pos vo,show 2^h*(3*m)=3*(2^h*m) by ac_rfl]
      omega
    have e2 : step (3*v+2)=3*step v+2 := by
      simp only [step,if_pos vo,if_pos o2]
      omega
    have H := ih (3*m) (step v) e1
    change orbit (step v) h+1=3^(h+1)*m ∧
      orbit (step (3*v+2)) h=3*orbit (step v) h+2
    rw [e2]
    exact ⟨H.1.trans (by rw [Nat.pow_succ,Nat.mul_assoc]),H.2⟩

theorem terminal (V : Nat) (h : V%4=2) : Conv (3*V+2) → Conv V := by
  have E : orbit V 2=orbit (3*V+2) 2 := by
    have e : V%2=0 := by omega
    have f : (3*V+2)%2=0 := by omega
    have o : (V/2)%2=1 := by omega
    have z : ((3*V+2)/2)%2=0 := by omega
    change step (step V)=step (step (3*V+2))
    have l : step V=V/2 := by simp [step,e]
    have r : step (3*V+2)=(3*V+2)/2 := by simp [step,f]
    rw [l,r]
    unfold step
    rw [if_pos o,if_neg (by omega : ¬ ((3*V+2)/2)%2=1)]
    omega
  intro H
  apply (conv_shift V 2).mp
  rw [E]
  exact (conv_shift _ 2).mpr H

theorem middle (v d m : Nat) (equ : v+1=2^(5+d)*m) (g : (3^(5+d)*m)%4=3) :
    Conv (3*v+2) → Conv v := by
  have H := oddRun (5+d) m v equ
  intro c
  apply (conv_shift v (5+d)).mp
  apply terminal _ (by omega)
  rw [←H.2]
  exact (conv_shift _ (5+d)).mpr c

def O : Prog := ⟨164312,262144⟩
def J1 : Prog := ⟨19496,31104⟩
def J2 : Prog := ⟨29244,46656⟩
def V : Prog := ⟨1184383,1889568⟩
def threeV : Prog := ⟨3*V.a+2,3*V.d⟩
def Guard (z : Nat) := ∃ d m, 37012+59049*z=2^d*m ∧ (3^(5+d)*m)%4=3
def Hit (s : Nat) := ∃ z, Guard z ∧ s=O.eval z
theorem pay (z : Nat) (g : Guard z) (ih : ∀ t, t<O.eval z → Idom root t → Transfer (27*t)) : Transfer (27*O.eval z) := by
  obtain ⟨d,m,e,c⟩:=g
  have dom1 : Idom root (J1.eval z) := by
    refine ⟨⟨40,128⟩,152+243*z,by decide +kernel,?_⟩
    simp [J1,Prog.eval,Nat.mul_add,Nat.mul_assoc]
    omega
  have dom2 : Idom root (J2.eval z) := by
    refine ⟨⟨60,192⟩,152+243*z,by decide +kernel,?_⟩
    simp [J2,Prog.eval,Nat.mul_add,Nat.mul_assoc]
    omega
  have p1 := ih _ (by dsimp [J1,O,Prog.eval]; omega) dom1
  have p2 := ih _ (by dsimp [J2,O,Prog.eval]; omega) dom2
  have Hx := meet_conv (xp J1) 0 (xp O) 11 (by decide +kernel) z
  have Hv := meet_conv threeV 0 (yp J1) 2 (by decide +kernel) z
  have Hw := meet_conv (xp J2) 1 V 0 (by decide +kernel) z
  have Hy := meet_conv (yp O) 16 (yp J2) 4 (by decide +kernel) z
  have vE : V.eval z+1=2^(5+d)*m := by
    have H : V.eval z+1=32*(37012+59049*z) := by dsimp [V,Prog.eval]; omega
    rw [H,e,show (2:Nat)^(5+d)=2^5*2^d by rw [Nat.pow_add],Nat.mul_assoc]
  have M := middle (V.eval z) d m vE c
  have v3 : threeV.eval z=3*V.eval z+2 := by dsimp [threeV,V,Prog.eval]; omega
  rw [v3] at Hv
  rw [xp_eval,xp_eval] at Hx
  rw [yp_eval] at Hv
  rw [xp_eval] at Hw
  rw [yp_eval,yp_eval] at Hy
  exact fun H => Hy (p2 (Hw (M (Hv (p1 (Hx H))))))
#print axioms oddRun
#print axioms middle
#print axioms pay
end NexoR370PositiveComponentAdaptive
