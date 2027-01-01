import Job70RedV47Delta1021
import RedV47DoubleCylinder
namespace RedV47Joint
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
open RedV45Adaptive (s t J M N Kp Z V A L Kplus paidJ LAt orgAt zAt vAt KplusAt)
def Guard (w : Nat) : Prop :=
  (∃ n : Nat, orbit (Kp.at w+2) n=orbit (X (Kp.at w)) n) ∧
  (∃ m : Nat, orbit (RedV45Adaptive.A.at w) m=orbit (3*RedV45Adaptive.A.at w-2) m)
theorem guardDense (k r : Nat) : ∃ n s : Nat, s<2^n ∧ ∀ t : Nat, Guard (r+2^k*(s+2^n*t)) := by
  obtain ⟨n,s,hs,H⟩:=RedV47.doubleCylinderMeet 14 1 (Kp.a+2) 49269609804781974438694403402127765867 (3*Kp.a+2)
    7 1 RedV45Adaptive.A.a 11972515182562019788602740026717047105681 (3*RedV45Adaptive.A.a-2) k r (by decide) (by decide)
  refine ⟨n,s,hs,?_⟩
  intro t
  let w:=r+2^k*(s+2^n*t)
  change Guard w
  have E1:Kp.at w+2=Kp.a+2+2^14*49269609804781974438694403402127765867*w := by dsimp [Kp,Prog.at];omega
  have E2:X (Kp.at w)=3*Kp.a+2+3^1*(2^14*49269609804781974438694403402127765867)*w := by dsimp [Kp,Prog.at,X];omega
  have E3:RedV45Adaptive.A.at w=RedV45Adaptive.A.a+2^7*11972515182562019788602740026717047105681*w := by dsimp [RedV45Adaptive.A,Prog.at] <;> omega
  have E4:3*RedV45Adaptive.A.at w-2=3*RedV45Adaptive.A.a-2+3^1*(2^7*11972515182562019788602740026717047105681)*w := by dsimp [RedV45Adaptive.A,Prog.at] <;> omega
  unfold Guard
  rw [E1,E2,E4,E3]
  exact H t

theorem transferM (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) : Transfer (M.at w) := by
  obtain ⟨⟨n,Meet⟩,_⟩:=G
  have H1 := shift_meet (xp M) 8 Kplus 0 (by decide +kernel) w
  have H2 := shift_meet (yp Kp) 0 (yp M) 8 (by decide +kernel) w
  rw [xp_at,KplusAt] at H1
  rw [yp_at,yp_at] at H2
  intro c
  have d := (converges_shift _ n).mpr (H1 c)
  rw [Meet] at d
  exact H2 (paidJ w get ((converges_shift _ _).mp d))

theorem transferN (w : Nat) (G : Guard w) : Transfer (N.at w) := by
  obtain ⟨_,⟨k,HN⟩⟩:=G
  have L1 := shift_meet (xp N) 19 L 0 (by decide +kernel) w
  have L2 := shift_meet RedV45Adaptive.A 0 (yp N) 19 (by decide +kernel) w
  rw [xp_at,LAt] at L1
  rw [yp_at] at L2
  intro c
  have d:Converges (3*RedV45Adaptive.A.at w-2):=L1 c
  have q:Converges (orbit (3*RedV45Adaptive.A.at w-2) k) := (converges_shift _ _).mpr d
  rw [←HN] at q
  exact L2 ((converges_shift _ _).mp q)

theorem transferJ (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) : Transfer (RedV45Adaptive.J.at w) := by
  have H1 := shift_meet (xp RedV45Adaptive.J) 1 (xp M) 2 (by decide +kernel) w
  have H2 := shift_meet (yp M) 0 (xp N) 4 (by decide +kernel) w
  have H3 := shift_meet (yp N) 10 (yp RedV45Adaptive.J) 5 (by decide +kernel) w
  rw [xp_at,xp_at] at H1
  rw [yp_at,xp_at] at H2
  rw [yp_at,yp_at] at H3
  exact fun H => H3 (transferN w G (H2 (transferM w G get (H1 H))))
theorem bridge (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) :
    Converges (Q19Second.z.at (t w)) → Converges (Q19Second.highZ.at (t w)) := by
  have H1 := shift_meet Z 1 (xp RedV45Adaptive.J) 6 (by decide +kernel) w
  have H2 := shift_meet (yp RedV45Adaptive.J) 5 V 0 (by decide +kernel) w
  rw [zAt,xp_at] at H1
  rw [yp_at,vAt] at H2
  exact fun h => H2 (transferJ w G get (H1 h))
theorem paid (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) : Transfer (Q19Second.org (t w)) := by
  have L := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (t w)
  have R := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (t w)
  exact Q19Last.transfer_of_bridge _ get (fun h => R (bridge w G get (L h)))
#print axioms paid
#print axioms transferM
end RedV47Joint
