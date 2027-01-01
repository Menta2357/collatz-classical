import RedV81ReverseLoop
namespace RedV82DirectSeven
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock RedV78GapTwoBank
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
def GoodSeven (w : Nat) : Prop := w%32=23
theorem generic (r : Nat) (phase : r%32=7) : Converges (3*r+2) → Converges r := by
  let v:=r/32
  have E : r=7+32*v := by omega
  have A : 3*r+2=23+96*v := by omega
  have H := shift_meet ⟨23,96⟩ 5 ⟨7,32⟩ 5 (by decide +kernel) v
  dsimp [Prog.at] at H
  rw [A,E]
  exact H
theorem gapSeven (w : Nat) (good : GoodSeven w) :
    Converges (Lref.at w) → Converges (Rref.at w) := by
  have E : Lref.at w=3*Rref.at w+2 := by dsimp [Lref,Rref,Prog.at];omega
  have phase : Rref.at w%32=7 := by
    unfold GoodSeven at good
    dsimp [Rref,Prog.at]
    omega
  rw [E]
  exact generic _ phase
theorem bridge (w : Nat) (good : GoodSeven w) (get : Get (Q19Second.org (tRef w))) :
    Converges (Q19Second.z.at (tRef w)) → Converges (Q19Second.highZ.at (tRef w)) := by
  have H0 := shift_meet Zref 13 Lref 0 (by decide +kernel) w
  have H1 := shift_meet Rref 0 (xp S0) 21 (by decide +kernel) w
  have H2 := shift_meet (yp S0) 21 (xp S1) 15 (by decide +kernel) w
  have H3 := shift_meet (yp S1) 15 (xp S2) 11 (by decide +kernel) w
  have H4 := shift_meet (yp S2) 11 Vref 13 (by decide +kernel) w
  rw [zRefAt] at H0
  rw [xp_at] at H1
  rw [yp_at,xp_at] at H2 H3
  rw [yp_at,vRefAt] at H4
  exact fun HZ => H4 (paidS2 w get (H3 (paidS1 w get (H2 (paidS0 w get (H1 (gapSeven w good (H0 HZ))))))))
theorem paid (v : Nat) (good : GoodSeven v) (get : Get (Q19Second.org (tRef v))) : Transfer (Q19Second.org (tRef v)) := by
  have L := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (tRef v)
  have R := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (tRef v)
  exact Q19Last.transfer_of_bridge _ get (fun h => R (bridge v good get (L h)))
#print axioms generic
#print axioms gapSeven
#print axioms paid
end RedV82DirectSeven
