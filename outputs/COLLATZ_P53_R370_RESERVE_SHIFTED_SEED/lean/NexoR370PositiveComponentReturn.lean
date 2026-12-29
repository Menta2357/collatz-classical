import NexoR370PositiveComponentCombined
namespace NexoR370PositiveComponentReturn
open Pruned370 Selector370Data
open NexoR370PositiveComponentAdaptive (oddRun O J1 J2 V threeV)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem terminalReverse (W : Nat) (h : W%4=2) : Conv W → Conv (3*W+2) := by
  have E : orbit W 2=orbit (3*W+2) 2 := by
    have e : W%2=0 := by omega
    have f : (3*W+2)%2=0 := by omega
    have o : (W/2)%2=1 := by omega
    have z : ((3*W+2)/2)%2=0 := by omega
    change step (step W)=step (step (3*W+2))
    have l : step W=W/2 := by simp [step,e]
    have r : step (3*W+2)=(3*W+2)/2 := by simp [step,f]
    rw [l,r]
    unfold step
    rw [if_pos o,if_neg (by omega : ¬ ((3*W+2)/2)%2=1)]
    omega
  intro H
  apply (conv_shift (3*W+2) 2).mp
  rw [←E]
  exact (conv_shift _ 2).mpr H

theorem secondRun (u e n : Nat) (eu : u+1=2^e*(9*n)) (g : (9*3^e*n)%4=3) :
    Conv u → Conv (3*u+2) := by
  have H := oddRun e (9*n) u eu
  have HG : (3^e*(9*n))%4=3 := by rwa [show 3^e*(9*n)=9*3^e*n by ac_rfl]
  intro c
  apply (conv_shift _ e).mp
  rw [H.2]
  apply terminalReverse _ (by omega)
  exact (conv_shift _ e).mpr c

theorem returnBlock (k e n : Nat) (ek : k+1=2^e*n) (g : (9*3^e*n)%4=3) :
    Conv (9*(16*k+14)+2) → Conv (16*k+14) := by
  have L := meet_conv ⟨8,9⟩ 0 ⟨128,144⟩ 4 (by decide +kernel) k
  have R := meet_conv ⟨14,16⟩ 4 ⟨26,27⟩ 0 (by decide +kernel) k
  have eu : 8+9*k+1=2^e*(9*n) := by
    rw [show 2^e*(9*n)=9*(2^e*n) by ac_rfl,←ek]
    omega
  have H := secondRun (8+9*k) e n eu g
  simp only [Prog.eval] at L R
  rw [show 128+144*k=9*(16*k+14)+2 by omega] at L
  rw [show 14+16*k=16*k+14 by omega,show 26+27*k=3*(8+9*k)+2 by omega] at R
  exact fun C => R (H (L C))

theorem reverseBlock (b : Nat) : Conv (3*(4*b)+2) → Conv (9*b+2) := by
  have h := meet_conv ⟨2,9⟩ 0 ⟨2,12⟩ 2 (by decide +kernel) b
  simp only [Prog.eval] at h
  rwa [show 2+12*b=3*(4*b)+2 by omega,show 2+9*b=9*b+2 by omega] at h

theorem forwardBlock (b : Nat) : Conv b → Conv (4*b) := by
  have h := meet_conv ⟨0,4⟩ 2 ⟨0,1⟩ 0 (by decide +kernel) b
  simpa [Prog.eval] using h

theorem middleReturn (v d m e n : Nat) (eq : v+1=2^(5+d)*m)
    (er : 3^(5+d)*m+7=2^(6+e)*n)
    (g : (9*3^e*n)%4=3) : Conv (3*v+2) → Conv v := by
  have H := oddRun (5+d) m v eq
  have nn : 0<n := by
    cases n with
    | zero => simp at g
    | succ n => omega
  let k := 2^e*n-1
  have kn : k+1=2^e*n := by
    have p : 0<2^e*n:=Nat.mul_pos (Nat.pow_pos (by decide)) nn
    unfold k
    omega
  have er' : 3^(5+d)*m+7=64*(k+1) := by
    rw [kn,←Nat.mul_assoc,←show (2:Nat)^(6+e)=64*2^e by rw [Nat.pow_add]]
    exact er
  have E : orbit v (5+d)=4*(16*k+14) := by omega
  intro C
  have L := (conv_shift (3*v+2) (5+d)).mpr C
  rw [H.2,E] at L
  apply (conv_shift v (5+d)).mp
  rw [E]
  exact forwardBlock _ (returnBlock k e n kn g (reverseBlock _ L))

def Guard (z : Nat) := ∃ d m e n, 37012+59049*z=2^d*m ∧ m%2=1 ∧
  3^(5+d)*m+7=2^(6+e)*n ∧ (9*3^e*n)%4=3
def Hit (s : Nat) := ∃ z, Guard z ∧ s=O.eval z
theorem pay (z : Nat) (g : Guard z) (ih : ∀ t, t<O.eval z → Idom root t → Transfer (27*t)) : Transfer (27*O.eval z) := by
  obtain ⟨d,m,e,n,eq,_,er,c⟩:=g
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
    rw [H,eq,show (2:Nat)^(5+d)=2^5*2^d by rw [Nat.pow_add],Nat.mul_assoc]
  have M := middleReturn (V.eval z) d m e n vE er c
  have v3 : threeV.eval z=3*V.eval z+2 := by dsimp [threeV,V,Prog.eval]; omega
  rw [v3] at Hv
  rw [xp_eval,xp_eval] at Hx
  rw [yp_eval] at Hv
  rw [xp_eval] at Hw
  rw [yp_eval,yp_eval] at Hy
  exact fun H => Hy (p2 (Hw (M (Hv (p1 (Hx H))))))
#print axioms returnBlock
#print axioms middleReturn
#print axioms pay
end NexoR370PositiveComponentReturn
