import TailUniformBudget
namespace TailCounterexampleOrigin
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org x z highZ target)
open RepairCore (Hi)
open TerrasClock (orbit)
set_option maxHeartbeats 1500000

-- Not an admissible transfer: this changes the induction obligation to convergence.
theorem transferFromSmall (t H d : Nat) (hh : 200≤H) (even : H%2=0)
    (hd : 0<d) (line : OriginJ5.RealLine t H d)
    (get : Get (org t)) (small : Converges (3^101*d-1)) : Transfer (org t) := by
  let k := (H-100)/2
  have eqH : H=2*k+100 := by dsimp [k];omega
  have nk : k≠7 := by intro h; omega
  have mid := ExponentCompress.conditional t H d k 100 hd nk (by decide) eqH line get (fun _=>small)
  have e : 128*(2^H*d)=9*z.at t+7 := line
  have c : z.at t=113+128*(z.at t/128) := by omega
  have v : 2^H*d=8+9*(z.at t/128) := by omega
  obtain ⟨j,s,vj⟩ : ∃ j, z.at t=113+128*j ∧ 2^H*d=8+9*j := ⟨z.at t/128,c,v⟩
  have low : orbit (z.at t) 7=2^H*d := by
    rw [s,vj]
    exact (RepairCore.seven j).1
  have high : orbit (highZ.at t) 7=27*(2^H*d)-1 := by
    rw [show highZ.at t=Hi (z.at t) by dsimp [highZ,Hi,z,Prog.at];omega,s,vj]
    exact (RepairCore.seven j).2
  apply Q19Last.transfer_of_bridge t get
  have left := shift_meet x 2 z 0 (by decide +kernel) t
  have right := shift_meet highZ 0 target 2 (by decide +kernel) t
  intro start
  apply right
  apply (converges_shift _ 7).mp
  rw [high]
  apply mid
  rw [←low]
  exact (converges_shift _ 7).mpr (left start)

theorem smaller (t H d : Nat) (hh : 200≤H) (hd : 0<d)
    (line : OriginJ5.RealLine t H d) : 0<3^101*d-1 ∧ 3^101*d-1<org t := by
  have b := OriginJ5.scale t
  unfold OriginJ5.RealLine at line
  rw [←line] at b
  have hp := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<2) hh)
  change 2^200*d≤2^H*d at hp
  omega

theorem badSmaller (t H d : Nat) (hh : 200≤H) (even : H%2=0)
    (hd : 0<d) (line : OriginJ5.RealLine t H d) (get : Get (org t))
    (bad : ¬ Transfer (org t)) :
    ∃ n, 0<n ∧ n<org t ∧ ¬Converges n := by
  refine ⟨3^101*d-1,(smaller t H d hh hd line).1,(smaller t H d hh hd line).2,?_⟩
  exact fun h => bad (transferFromSmall t H d hh even hd line get h)
#print axioms badSmaller
end TailCounterexampleOrigin
