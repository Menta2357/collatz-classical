import R370Y58HeightBase
import R370Y58HeightCRT

namespace R370Y58Height
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

private theorem lowPrefix (r : Nat) :
    orbit (q.at (4*r)) 2 = 1+center r := by
  have book := meet_sound ⟨22982448920914237358,600378541187996484⟩ 2
    ⟨17236836690685678019,450283905890997363⟩ 0 (by decide +kernel) r
  change orbit (22982448920914237358+600378541187996484*r) 2 =
    17236836690685678019+450283905890997363*r at book
  have x : q.at (4*r) = 22982448920914237358+600378541187996484*r := by
    dsimp [q,Prog.at]; omega
  have y : 1+center r = 17236836690685678019+450283905890997363*r := by
    unfold center
    omega
  simpa only [x,y] using book

private theorem highPrefix (r : Nat) :
    orbit (9*q.at (4*r)+2) 2 = 2+3*center r := by
  have book := meet_sound ⟨206842040288228136224,5403406870691968356⟩ 2
    ⟨51710510072057034056,1350851717672992089⟩ 0 (by decide +kernel) r
  change orbit (206842040288228136224+5403406870691968356*r) 2 =
    51710510072057034056+1350851717672992089*r at book
  have x : 9*q.at (4*r)+2 = 206842040288228136224+5403406870691968356*r := by
    dsimp [q,Prog.at]; omega
  have y : 2+3*center r = 51710510072057034056+1350851717672992089*r := by
    unfold center
    omega
  simpa only [x,y] using book

private theorem lowStep (u : Nat) : orbit (1+4*u) 2 = 1+3*u :=
  meet_sound ⟨1,4⟩ 2 ⟨1,3⟩ 0 (by decide +kernel) u

private theorem highStep (u : Nat) : orbit (2+12*u) 2 = 2+9*u :=
  meet_sound ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) u

/-- Two physical steps on each side per layer of 4. -/
theorem normalize (h b : Nat) :
    orbit (1+4^h*b) (2*h) = 1+3^h*b ∧
    orbit (2+3*(4^h*b)) (2*h) = 2+3*(3^h*b) := by
  induction h generalizing b with
  | zero => simp [orbit]
  | succ h ih =>
    have e : 4^(h+1)*b=4*(4^h*b) := by rw [Nat.pow_succ]; ac_rfl
    have e3 : 3^(h+1)*b=3^h*(3*b) := by rw [Nat.pow_succ,Nat.mul_assoc]
    have step : 4^h*(3*b)=3*(4^h*b) := by ac_rfl
    have hi : 3*(4*(4^h*b))=12*(4^h*b) := by rw [← Nat.mul_assoc]
    have ho : 3*(3*(4^h*b))=9*(4^h*b) := by rw [← Nat.mul_assoc]
    have clk : 2*(h+1)=2+2*h := by omega
    obtain ⟨lo,up⟩ := ih (3*b)
    rw [step] at lo up
    rw [ho] at up
    constructor
    · rw [e, e3, clk, orbit_add, lowStep]
      exact lo
    · rw [e, hi, e3, clk, orbit_add, highStep]
      exact up

private theorem terminal (z : Nat) (phase : z%64=2) :
    orbit (2+3*z) 6 = orbit (1+z) 6 := by
  let k := z/64
  have eq : z=2+64*k := by
    have h := Nat.div_add_mod z 64
    dsimp [k]; omega
  have book := meet_sound ⟨8,192⟩ 6 ⟨3,64⟩ 6 (by decide +kernel) k
  change orbit (8+192*k) 6 = orbit (3+64*k) 6 at book
  rw [eq,show 2+3*(2+64*k)=8+192*k by omega,show 1+(2+64*k)=3+64*k by omega]
  exact book

theorem heightMeet (h r : Nat) (good : Good h r) :
    orbit (Y (a.at (4*r))) (58+2*h) =
      orbit (Y (j.at (4*r))) (47+2*h) := by
  obtain ⟨b,eq,phase⟩ := good
  calc
    orbit (Y (a.at (4*r))) (58+2*h) = orbit (2+3*(3^h*b)) 6 := by
      rw [show 58+2*h=50+(2+(2*h+6)) by omega, orbit_add, yOrigin,
        orbit_add, highPrefix, eq, orbit_add, (normalize h b).2]
    _ = orbit (1+3^h*b) 6 := terminal _ phase
    _ = orbit (Y (j.at (4*r))) (47+2*h) := by
      rw [show 47+2*h=39+(2+(2*h+6)) by omega, orbit_add, ySource,
        orbit_add, lowPrefix, eq, orbit_add, (normalize h b).1]

theorem transfer (h r : Nat) (good : Good h r) (src : Transfer (j.at (4*r))) :
    Transfer (a.at (4*r)) := by
  intro conv
  have hx := (converges_shift (X (a.at (4*r))) 17).mpr conv
  rw [xMeet] at hx
  have hy := (converges_shift (Y (j.at (4*r))) (47+2*h)).mpr
    (src ((converges_shift (X (j.at (4*r))) 6).mp hx))
  rw [← heightMeet h r good] at hy
  exact (converges_shift (Y (a.at (4*r))) (58+2*h)).mp hy

end R370Y58Height
