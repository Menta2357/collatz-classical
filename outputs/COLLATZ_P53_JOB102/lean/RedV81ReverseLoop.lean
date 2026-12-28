import RedV80MinusLoop
namespace RedV81ReverseLoop
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock RedV78GapTwoBank
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
def Exit (r : Nat) : Prop := r%4=2 ∨ r%8=1 ∨ r%16=11
theorem loopReverse (h u : Nat) (hu : 0<u) (exit : Exit (81^h*u-1)) :
    Converges (16^h*u-1) → Converges (3*(16^h*u-1)+2) := by
  induction h generalizing u with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at exit ⊢
    exact RedV80MinusLoop.gapTwoReverse _ exit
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
    have HL := shift_meet ⟨242,243⟩ 0 ⟨47,48⟩ 4 (by decide +kernel) (v-1)
    have HR := shift_meet ⟨15,16⟩ 4 ⟨80,81⟩ 0 (by decide +kernel) (v-1)
    dsimp [Prog.at] at HL HR
    have H := ih (81*u) (by omega) (by simpa only [E] using exit)
    rw [A,C]
    intro H0
    have H1 := HR (by simpa [Nat.add_comm] using H0)
    have H2 : Converges (16^h*(81*u)-1) := by
      rw [←B]
      simpa [Nat.add_comm] using H1
    have H3 := H H2
    rw [←B,D] at H3
    exact HL H3
def B (w : Nat) := 8+9*(Rref.at w/16)
def C (w : Nat) := 2+3*(B w/8)
def GoodReverse (w : Nat) : Prop :=
  w%16=12 ∧ B w%8=6 ∧ ∃ h u : Nat, 0<u ∧ C w=16^h*u-1 ∧ Exit (81^h*u-1)
theorem gapReverse (w : Nat) (good : GoodReverse w) : Converges (Lref.at w) → Converges (Rref.at w) := by
  obtain ⟨g,bg,h,u,hu,E,exit⟩ := good
  let r:=Rref.at w
  have phase : r%16=12 := by dsimp [r,Rref,Prog.at];omega
  have L : Lref.at w=38+48*(r/16) := by
    have e : Lref.at w=3*r+2 := by dsimp [r,Lref,Rref,Prog.at];omega
    omega
  have R0 : r=12+16*(r/16) := by omega
  have HB : B w=6+8*(B w/8) := by omega
  have A : 3*B w-2=16+24*(B w/8) := by omega
  have H0 := shift_meet ⟨38,48⟩ 4 ⟨22,27⟩ 0 (by decide +kernel) (r/16)
  have H1 := shift_meet ⟨16,24⟩ 3 ⟨2,3⟩ 0 (by decide +kernel) (B w/8)
  have H2 := shift_meet ⟨8,9⟩ 0 ⟨6,8⟩ 3 (by decide +kernel) (B w/8)
  have H3 := shift_meet ⟨8,9⟩ 0 ⟨12,16⟩ 4 (by decide +kernel) (r/16)
  dsimp [Prog.at] at H0 H1 H2 H3
  have E0 : 3*B w-2=22+27*(r/16) := by dsimp [B,r];omega
  rw [←E0] at H0
  rw [←A] at H1
  have E1 : 8+9*(B w/8)=3*C w+2 := by dsimp [C];omega
  rw [E1,←HB] at H2
  have loop := loopReverse h u hu exit
  rw [←E] at loop
  rw [L]
  change Converges (38+48*(r/16)) → Converges r
  intro H
  have H4 := H1 (H0 H)
  have P : Converges (C w) := H4
  have H5 := H2 (loop P)
  rw [R0]
  exact H3 H5
theorem bridge (w : Nat) (good : GoodReverse w) (get : Get (Q19Second.org (tRef w))) :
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
  exact fun HZ => H4 (paidS2 w get (H3 (paidS1 w get (H2 (paidS0 w get (H1 (gapReverse w good (H0 HZ))))))))
theorem paid (v : Nat) (good : GoodReverse v) (get : Get (Q19Second.org (tRef v))) : Transfer (Q19Second.org (tRef v)) := by
  have L := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (tRef v)
  have R := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (tRef v)
  exact Q19Last.transfer_of_bridge _ get (fun h => R (bridge v good get (L h)))
#print axioms loopReverse
#print axioms gapReverse
#print axioms paid
end RedV81ReverseLoop
