import NexoReserveSlope
namespace NexoMersenneReserveComplete
open TerrasClock CollatzCharacterBridge.CoberturaInverted
open NexoMersenneActualProgression (I)
open NexoMersenneReserveClock (seed)
open NexoMersenneModularGuardV3 (m mlarge)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem seedMeet (u : Nat) : orbit (X (seed u)) 22=orbit (Y (seed u)) 22 := by
  have ex : X (seed u)= X (seed 0)+2^22*(3*u) := by unfold X seed; omega
  have ey : Y (seed u)= Y (seed 0)+2^22*(27*u) := by unfold Y seed; omega
  rw [ex,ey,(cylinder _ _ _).1,(cylinder _ _ _).1]
  have C : oddCount (X (seed 0)) 22=15 := by decide
  have D : oddCount (Y (seed 0)) 22=13 := by decide
  rw [C,D]
  have EX : orbit (X (seed 0)) 22=26820125 := by decide
  have EY : orbit (Y (seed 0)) 22=26820125 := by decide
  rw [EX,EY]
  norm_num
  ring

theorem boundedBridge (a b x y k l s t r : Nat)
    (J : orbit x r=orbit y r)
    (Xmeet : orbit a k=orbit x s) (Ymeet : orbit b l=orbit y t)
    (_hs : s≤r ∨ r≤s) :
    ∃ k' l', k'≤k+max r (max s t) ∧ l'≤l+max r (max s t) ∧ orbit a k'=orbit b l' := by
  let M := max r (max s t)
  have hr : r≤M := Nat.le_max_left _ _
  have hx : s≤M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hy : t≤M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  refine ⟨k+(M-s),l+(M-t),by omega,by omega,?_⟩
  rw [orbit_add a k,orbit_add b l,Xmeet,Ymeet,←orbit_add,←orbit_add]
  rw [show s+(M-s)=M by omega,show t+(M-t)=M by omega]
  rw [←show r+(M-r)=M by omega,orbit_add x r,orbit_add y r,J]

theorem noReserve (z : Nat) : ¬R370ReserveShiftedSeedActive.Cut (I z) := by
  rintro ⟨p,g,v,E⟩
  obtain ⟨hu,hV,hd,htx,hsx,hty,hsy,hx,hy⟩ := g
  let u := p.u+p.V*v
  have K := NexoReserveSlope.seedForm p v
  change (NexoReserveShiftedSeedRouter.K p).eval v=seed u at K
  have Xmeet := Pruned370.meet_sound _ _ _ _ hx v
  have Ymeet := Pruned370.meet_sound _ _ _ _ hy v
  rw [R370OrbitAdapter.orbit_eq,R370OrbitAdapter.orbit_eq,NexoReserveShiftedSeedRouter.x_eval,NexoReserveShiftedSeedRouter.x_eval,←E,K] at Xmeet
  rw [R370OrbitAdapter.orbit_eq,R370OrbitAdapter.orbit_eq,NexoReserveShiftedSeedRouter.y_eval,NexoReserveShiftedSeedRouter.y_eval,←E,K] at Ymeet
  change orbit (X (I z)) p.tx=orbit (X (seed u)) p.sx at Xmeet
  change orbit (Y (seed u)) p.sy=orbit (Y (I z)) p.ty at Ymeet
  obtain ⟨k,l,kh,lh,J⟩ := boundedBridge _ _ _ _ _ _ _ _ 22 (seedMeet u) Xmeet Ymeet.symm (le_total _ _)
  have mh : max 22 (max p.sx p.sy)≤133 := max_le (by decide) (max_le hsx hsy)
  exact NexoMersenneClockSeparation.noMeet z k l (Nat.le_trans (by omega : k≤520) (mlarge z)) (Nat.le_trans (by omega : l≤520) (mlarge z)) J

theorem fresh (z : Nat) : CentralBridge.LiveNow (I z) ∧ ¬K2Live438.Updated (I z) :=
  ⟨NexoMersenneLiveNowV3.live z,fun h => noReserve z ((NexoMersenneLegacyFinal.screen z).mp h)⟩

#print axioms seedMeet
#print axioms boundedBridge
#print axioms noReserve
#print axioms fresh
end NexoMersenneReserveComplete
