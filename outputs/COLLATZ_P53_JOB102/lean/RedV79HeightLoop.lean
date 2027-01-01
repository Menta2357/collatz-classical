import RedV78GapTwoBank
namespace RedV79HeightLoop
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock RedV78GapTwoBank
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
def Exit (r : Nat) : Prop := r%4=2 ∨ r%8=1 ∨ r%16=11
theorem loopPaid (h u : Nat) (hu : 0<u) (exit : Exit (81^h*u-1)) :
    Converges (3*(16^h*u-1)+2) → Converges (16^h*u-1) := by
  induction h generalizing u with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at exit ⊢
    exact gapTwo _ exit
  | succ h ih =>
    let v := 16^h*u
    have hv : 0<v := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    have A : 16^(h+1)*u-1=16*(v-1)+15 := by
      rw [Nat.pow_succ,show (16^h*16)*u=16*(16^h*u) by ac_rfl]
      change 16*v-1=16*(v-1)+15
      omega
    have B : 81*(v-1)+80=16^h*(81*u)-1 := by
      rw [show 16^h*(81*u)=81*v by dsimp [v]; ac_rfl]
      omega
    have E : 81^h*(81*u)-1=81^(h+1)*u-1 := by rw [Nat.pow_succ];ac_rfl
    have C : 3*(16*(v-1)+15)+2=47+48*(v-1) := by omega
    have D : 3*(81*(v-1)+80)+2=242+243*(v-1) := by omega
    have HL := shift_meet ⟨47,48⟩ 4 ⟨242,243⟩ 0 (by decide +kernel) (v-1)
    have HR := shift_meet ⟨80,81⟩ 0 ⟨15,16⟩ 4 (by decide +kernel) (v-1)
    dsimp [Prog.at] at HL HR
    have H := ih (81*u) (by omega) (by simpa only [E] using exit)
    rw [A,C]
    intro H0
    have H1 := HL H0
    rw [←D,B] at H1
    have H2 := H H1
    rw [←B] at H2
    simpa [Nat.add_comm] using HR (by simpa [Nat.add_comm] using H2)
def GoodLoop (w : Nat) : Prop :=
  ∃ h u : Nat, 0<h ∧ 0<u ∧ Rref.at w=16^h*u-1 ∧ Exit (81^h*u-1)
theorem bridge (w : Nat) (good : GoodLoop w) (get : Get (Q19Second.org (tRef w))) :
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
  have eq : Lref.at w=3*Rref.at w+2 := by dsimp [Lref,Rref,Prog.at]; omega
  rw [eq] at H0
  obtain ⟨h,u,_,hu,E,exit⟩ := good
  have H := loopPaid h u hu exit
  rw [←E] at H
  exact fun HZ => H4 (paidS2 w get (H3 (paidS1 w get (H2 (paidS0 w get (H1 (H (H0 HZ))))))))
theorem paid (v : Nat) (good : GoodLoop v) (get : Get (Q19Second.org (tRef v))) : Transfer (Q19Second.org (tRef v)) := by
  have L := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (tRef v)
  have R := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (tRef v)
  exact Q19Last.transfer_of_bridge _ get (fun h => R (bridge v good get (L h)))
#print axioms loopPaid
#print axioms paid
end RedV79HeightLoop
