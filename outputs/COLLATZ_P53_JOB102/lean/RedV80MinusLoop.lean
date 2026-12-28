import RedV79HeightLoop
namespace RedV80MinusLoop
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock RedV78GapTwoBank
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
def Exit (r : Nat) : Prop := r%4=2 ∨ r%8=1 ∨ r%16=11
theorem gapTwoReverse (r : Nat) (good : r%4=2 ∨ r%8=1 ∨ r%16=11) :
    Converges r → Converges (3*r+2) := by
  rcases good with h|h|h
  · have H := shift_meet ⟨2,4⟩ 2 ⟨8,12⟩ 2 (by decide +kernel) (r/4)
    dsimp [Prog.at] at H
    have e : 2+4*(r/4)=r := by omega
    have e' : 8+12*(r/4)=3*r+2 := by omega
    rwa [e,e'] at H
  · have H := shift_meet ⟨1,8⟩ 3 ⟨5,24⟩ 3 (by decide +kernel) (r/8)
    dsimp [Prog.at] at H
    have e : 1+8*(r/8)=r := by omega
    have e' : 5+24*(r/8)=3*r+2 := by omega
    rwa [e,e'] at H
  · have H := shift_meet ⟨11,16⟩ 4 ⟨35,48⟩ 4 (by decide +kernel) (r/16)
    dsimp [Prog.at] at H
    have e : 11+16*(r/16)=r := by omega
    have e' : 35+48*(r/16)=3*r+2 := by omega
    rwa [e,e'] at H
theorem minusTerminal (b : Nat) (phase : b%4=3) (exit : Exit ((3*b-1)/4)) :
    Converges (3*b-1) → Converges b := by
  let v:=b/4
  have E : b=4*v+3 := by omega
  have R : (3*b-1)/4=3*v+2 := by omega
  have A : 3*b-1=8+12*v := by omega
  have B : b=3+4*v := by omega
  have HL := shift_meet ⟨8,12⟩ 2 ⟨2,3⟩ 0 (by decide +kernel) v
  have HR := shift_meet ⟨8,9⟩ 0 ⟨3,4⟩ 2 (by decide +kernel) v
  dsimp [Prog.at] at HL HR
  rw [R] at exit
  rw [A,B]
  intro H
  have H1 := HL H
  have H2 := gapTwoReverse (3*v+2) exit (by simpa [Nat.add_comm] using H1)
  have T : 3*(3*v+2)+2=8+9*v := by omega
  rw [T] at H2
  exact HR H2
theorem minusPaid (h u : Nat) (hu : 0<u) (phase : (1+3^h*u)%4=3)
    (exit : Exit ((3*(1+3^h*u)-1)/4)) :
    Converges (3*(1+4^h*u)-1) → Converges (1+4^h*u) := by
  induction h generalizing u with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at phase exit ⊢
    exact minusTerminal _ phase exit
  | succ h ih =>
    let v := 4^h*u
    have A : 1+4^(h+1)*u=1+4*v := by
      rw [Nat.pow_succ]
      dsimp [v]
      ac_rfl
    have C : 3*(1+4*v)-1=2+12*v := by omega
    have E : 1+3^h*(3*u)=1+3^(h+1)*u := by rw [Nat.pow_succ];ac_rfl
    have D : 1+4^h*(3*u)=1+3*v := by dsimp [v];ac_rfl
    have HL := shift_meet ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) v
    have HR := shift_meet ⟨1,3⟩ 0 ⟨1,4⟩ 2 (by decide +kernel) v
    dsimp [Prog.at] at HL HR
    have H := ih (3*u) (by omega) (by simpa only [E] using phase) (by simpa only [E] using exit)
    rw [A,C]
    intro H0
    have H1 := HL H0
    rw [D] at H
    have T : 3*(1+3*v)-1=2+9*v := by omega
    rw [T] at H
    have H2 := H H1
    exact HR H2
def B (w : Nat) := 2+3*(Rref.at w/16)
def GoodMinus (w : Nat) : Prop :=
  w%16=8 ∧ ∃ h u : Nat, 0<u ∧ B w=1+4^h*u ∧ (1+3^h*u)%4=3 ∧ Exit ((3*(1+3^h*u)-1)/4)
theorem gapMinus (w : Nat) (good : GoodMinus w) : Converges (Lref.at w) → Converges (Rref.at w) := by
  obtain ⟨g,h,u,hu,E,phase,exit⟩ := good
  let r:=Rref.at w
  have phase0 : r%16=8 := by dsimp [r,Rref,Prog.at];omega
  have A : Lref.at w=26+48*(r/16) := by
    have e : Lref.at w=3*r+2 := by dsimp [r,Lref,Rref,Prog.at];omega
    omega
  have B0 : r=8+16*(r/16) := by omega
  have HL := shift_meet ⟨26,48⟩ 4 ⟨5,9⟩ 0 (by decide +kernel) (r/16)
  have HR := shift_meet ⟨2,3⟩ 0 ⟨8,16⟩ 4 (by decide +kernel) (r/16)
  dsimp [Prog.at] at HL HR
  have H := minusPaid h u hu phase exit
  rw [←E] at H
  rw [A]
  change Converges (26+48*(r/16)) → Converges r
  intro H0
  have H1 := HL H0
  have T : 3*B w-1=5+9*(r/16) := by dsimp [B,r];omega
  rw [T] at H
  have H2 := H H1
  rw [B0]
  exact HR (by simpa [B,r] using H2)
theorem bridge (w : Nat) (good : GoodMinus w) (get : Get (Q19Second.org (tRef w))) :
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
  exact fun HZ => H4 (paidS2 w get (H3 (paidS1 w get (H2 (paidS0 w get (H1 (gapMinus w good (H0 HZ))))))))
theorem paid (v : Nat) (good : GoodMinus v) (get : Get (Q19Second.org (tRef v))) : Transfer (Q19Second.org (tRef v)) := by
  have L := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (tRef v)
  have R := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (tRef v)
  exact Q19Last.transfer_of_bridge _ get (fun h => R (bridge v good get (L h)))
#print axioms minusPaid
#print axioms gapMinus
#print axioms paid
end RedV80MinusLoop
