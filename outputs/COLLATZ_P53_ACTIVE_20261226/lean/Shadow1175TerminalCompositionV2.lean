import ShadowBurda1175FirstAbsorb
import ForwardQ64
namespace Shadow1175TerminalCompositionV2
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem bridge (r x y : Prog)
    (hx : meet (xp r) 24 x 0=true) (hy : meet (yp r) 24 y 0=true)
    (t : Nat) (pay : Converges (x.at t) → Converges (y.at t)) :
    Transfer (r.at t) := by
  have l := shift_meet (xp r) 24 x 0 hx t
  have R := meet_sound (yp r) 24 y 0 hy t
  rw [xp_at] at l
  rw [yp_at] at R
  intro start
  have C := pay (l start)
  apply (converges_shift _ 24).mp
  rw [R]
  exact C

theorem r0 (t : Nat) (guard : ForwardQ64.MinusGuard (57125046656+2541865828329*t)) :
    Transfer (1803397266583+80244904034304*t) := by
  apply bridge (⟨1803397266583,80244904034304⟩ : Prog) ⟨57125046656,2541865828329⟩ ⟨171375139967,7625597484987⟩
    (by decide +kernel) (by decide +kernel) t
  have step := ForwardQ64.minus _ guard
  change Converges (57125046656+2541865828329*t) → Converges (171375139967+7625597484987*t)
  rw [show 171375139967+7625597484987*t=3*(57125046656+2541865828329*t)-1 by omega]
  exact step

theorem r7 (t : Nat) (guard : ForwardQ64.MinusGuard (613158196603+2541865828329*t)) :
    Transfer (19356970024087+80244904034304*t) := by
  apply bridge (⟨19356970024087,80244904034304⟩ : Prog) ⟨613158196603,2541865828329⟩ ⟨1839474589808,7625597484987⟩
    (by decide +kernel) (by decide +kernel) t
  have step := ForwardQ64.minus _ guard
  change Converges (613158196603+2541865828329*t) → Converges (1839474589808+7625597484987*t)
  rw [show 1839474589808+7625597484987*t=3*(613158196603+2541865828329*t)-1 by omega]
  exact step

theorem r28 (t : Nat) (guard : ForwardQ64.MinusGuard (2281257646444+2541865828329*t)) :
    Transfer (72017688296599+80244904034304*t) := by
  apply bridge (⟨72017688296599,80244904034304⟩ : Prog) ⟨2281257646444,2541865828329⟩ ⟨6843772939331,7625597484987⟩
    (by decide +kernel) (by decide +kernel) t
  have step := ForwardQ64.minus _ guard
  change Converges (2281257646444+2541865828329*t) → Converges (6843772939331+7625597484987*t)
  rw [show 6843772939331+7625597484987*t=3*(2281257646444+2541865828329*t)-1 by omega]
  exact step

theorem r3 (t : Nat) (guard : ReverseAdaptiveQ64.Guard (886274904185+7625597484987*t)) :
    Transfer (9326357019799+80244904034304*t) := by
  apply bridge (⟨9326357019799,80244904034304⟩ : Prog) ⟨2658824712557,22876792454961⟩ ⟨886274904185,7625597484987⟩
    (by decide +kernel) (by decide +kernel) t
  have step := ReverseAdaptiveQ64.reverse _ guard
  change Converges (2658824712557+22876792454961*t) → Converges (886274904185+7625597484987*t)
  rw [show 2658824712557+22876792454961*t=3*(886274904185+7625597484987*t)+2 by omega]
  exact step

theorem r12 (t : Nat) (guard : ReverseAdaptiveQ64.Guard (1010324732279+2541865828329*t)) :
    Transfer (31895236279447+80244904034304*t) := by
  apply bridge (⟨31895236279447,80244904034304⟩ : Prog) ⟨3030974196839,7625597484987⟩ ⟨1010324732279,2541865828329⟩
    (by decide +kernel) (by decide +kernel) t
  have step := ReverseAdaptiveQ64.reverse _ guard
  change Converges (3030974196839+7625597484987*t) → Converges (1010324732279+2541865828329*t)
  rw [show 3030974196839+7625597484987*t=3*(1010324732279+2541865828329*t)+2 by omega]
  exact step

theorem r25 (t : Nat) (guard : ReverseAdaptiveQ64.Guard (18386619525341+22876792454961*t)) :
    Transfer (64494728543383+80244904034304*t) := by
  apply bridge (⟨64494728543383,80244904034304⟩ : Prog) ⟨55159858576025,68630377364883⟩ ⟨18386619525341,22876792454961⟩
    (by decide +kernel) (by decide +kernel) t
  have step := ReverseAdaptiveQ64.reverse _ guard
  change Converges (55159858576025+68630377364883*t) → Converges (18386619525341+22876792454961*t)
  rw [show 55159858576025+68630377364883*t=3*(18386619525341+22876792454961*t)+2 by omega]
  exact step

-- A concrete infinite subprogression in the former complement, h=0.
theorem newProgression (v : Nat) : Transfer (1803397266583+2507653251072*(352+2048*v)) := by
  have g : ForwardQ64.MinusGuard (57125046656+2541865828329*(11+64*v)) := by
    refine ⟨0,57125046656+2541865828329*(11+64*v)-1,by omega,?_⟩
    unfold ReverseQ64.Terminal
    left
    omega
  have H := r0 (11+64*v) g
  rw [show 1803397266583+2507653251072*(352+2048*v)=1803397266583+80244904034304*(11+64*v) by omega]
  exact H
end Shadow1175TerminalCompositionV2
