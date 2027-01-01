import RedV81ReverseLoop
namespace RedV83FiveLoop
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock RedV78GapTwoBank
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
def B (w : Nat) := 1+3*(Rref.at w/16)
def C (w : Nat) := 8+9*(B w/8)
def GoodFive (w : Nat) : Prop :=
  w%16=5 ∧ B w%8=7 ∧ ∃ h u : Nat, 0<u ∧ C w=16^h*u-1 ∧ RedV81ReverseLoop.Exit (81^h*u-1)
theorem gapFive (w : Nat) (good : GoodFive w) : Converges (Lref.at w) → Converges (Rref.at w) := by
  obtain ⟨g,bg,h,u,hu,E,exit⟩ := good
  let r:=Rref.at w
  have phase : r%16=5 := by dsimp [r,Rref,Prog.at];omega
  have L : Lref.at w=17+48*(r/16) := by
    have e : Lref.at w=3*r+2 := by dsimp [r,Lref,Rref,Prog.at];omega
    omega
  have R0 : r=5+16*(r/16) := by omega
  have HB : B w=7+8*(B w/8) := by omega
  have A : 9*B w+1=64+72*(B w/8) := by omega
  have H0 := shift_meet ⟨17,48⟩ 4 ⟨10,27⟩ 0 (by decide +kernel) (r/16)
  have H1 := shift_meet ⟨64,72⟩ 3 ⟨8,9⟩ 0 (by decide +kernel) (B w/8)
  have H2 := shift_meet ⟨26,27⟩ 0 ⟨7,8⟩ 3 (by decide +kernel) (B w/8)
  have H3 := shift_meet ⟨1,3⟩ 0 ⟨5,16⟩ 4 (by decide +kernel) (r/16)
  dsimp [Prog.at] at H0 H1 H2 H3
  have E0 : 9*B w+1=10+27*(r/16) := by dsimp [B,r];omega
  rw [←E0] at H0
  rw [←A] at H1
  have E1 : 26+27*(B w/8)=3*C w+2 := by dsimp [C];omega
  rw [E1,←HB] at H2
  have loop := RedV81ReverseLoop.loopReverse h u hu exit
  rw [←E] at loop
  rw [L]
  change Converges (17+48*(r/16)) → Converges r
  intro H
  have P : Converges (C w) := H1 (H0 H)
  have H5 := H2 (loop P)
  rw [R0]
  exact H3 H5
theorem bridge (w : Nat) (good : GoodFive w) (get : Get (Q19Second.org (tRef w))) :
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
  exact fun HZ => H4 (paidS2 w get (H3 (paidS1 w get (H2 (paidS0 w get (H1 (gapFive w good (H0 HZ))))))))
theorem paid (v : Nat) (good : GoodFive v) (get : Get (Q19Second.org (tRef v))) : Transfer (Q19Second.org (tRef v)) := by
  have L := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (tRef v)
  have R := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (tRef v)
  exact Q19Last.transfer_of_bridge _ get (fun h => R (bridge v good get (L h)))
#print axioms gapFive
#print axioms paid
end RedV83FiveLoop
