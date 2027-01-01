import Shadow1175DifferenceFour

namespace Shadow1175DifferenceFourProgression
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open Shadow1175Cut19BarrierV2 (j root)
open Shadow1175Inverse1607 (z high)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem inverseOfMeet (a k : Nat) (hit : orbit (27*a+22) k = orbit (27*a+26) k) :
    Converges (3*(8*a+7)-2) → Converges (8*a+7) := by
  obtain ⟨hl,hr⟩ := Shadow1175DifferenceFour.differenceFour a
  intro h
  have x := (converges_shift (3*(8*a+7)-2) 3).mpr h
  rw [hl] at x
  have y := (converges_shift (27*a+22) k).mpr x
  rw [hit] at y
  apply (converges_shift (8*a+7) 3).mp
  rw [hr]
  exact (converges_shift (27*a+26) k).mp y

theorem bridge (v : Nat) (inv : Converges (3*z.at v-2) → Converges (z.at v)) :
    Transfer (root.at (65536*v)) := by
  let row : Prog := ⟨10430608156231,135413275557888*65536⟩
  have l := shift_meet (xp row) 36 high 0 (by decide +kernel) v
  have r := shift_meet z 0 (yp row) 36 (by decide +kernel) v
  rw [xp_at] at l
  rw [yp_at] at r
  have eq : row.at v=j.at (65536*v) := by
    dsimp [row,Prog.at,j]
    omega
  rw [eq,Shadow1175Inverse1607.signature] at l
  rw [eq] at r
  exact Shadow1175Cut19BarrierV2.firstLink _ (fun h => r (inv (l h)))

def param (w : Nat) : Nat := 500315458340590206+819716834902011199488*w

private theorem zForm (w : Nat) :
    z.at (80+131072*w)=4002523666724721655+6557734679216089595904*w := by
  dsimp [z,Prog.at]
  omega

theorem sameCenter (w : Nat) :
    orbit (27*param w+22) 14 = 601056467682973454+984770902183611232881*w ∧
    orbit (27*param w+26) 14 = 601056467682973454+984770902183611232881*w := by
  have l := meet_sound ⟨13508517375195935584,22132354542354302386176⟩ 14
    ⟨601056467682973454,984770902183611232881⟩ 0 (by decide +kernel) w
  have r := meet_sound ⟨13508517375195935588,22132354542354302386176⟩ 14
    ⟨601056467682973454,984770902183611232881⟩ 0 (by decide +kernel) w
  have hl : 27*param w+22=13508517375195935584+22132354542354302386176*w := by
    unfold param
    omega
  have hr : 27*param w+26=13508517375195935588+22132354542354302386176*w := by
    unfold param
    omega
  rw [hl,hr]
  exact ⟨l,r⟩

theorem transfer (w : Nat) :
    Transfer (1803397266583+2507653251072*(19+256*(65536*(80+131072*w)))) := by
  have inv := inverseOfMeet (param w) 14 ((sameCenter w).1.trans (sameCenter w).2.symm)
  have e : z.at (80+131072*w)=8*param w+7 := by
    rw [zForm]
    unfold param
    omega
  rw [←e] at inv
  have a : root.at (65536*(80+131072*w))=
      1803397266583+2507653251072*(19+256*(65536*(80+131072*w))) := by
    dsimp [root,Prog.at]
    omega
  rw [←a]
  exact bridge _ inv

private theorem oldHitFails (w : Nat) : ¬Shadow1175Inverse1607.Hit (z.at (80+131072*w)) := by
  have l := meet_sound ⟨12007571000174164963,19673204037648268787712⟩ 16
    ⟨1202112935365946908,1969541804367222465762⟩ 0 (by decide +kernel) w
  have r := meet_sound ⟨4002523666724721655,6557734679216089595904⟩ 16
    ⟨400704311788648969,656513934789074155254⟩ 0 (by decide +kernel) w
  unfold Shadow1175Inverse1607.Hit
  rw [zForm,show 3*(4002523666724721655+6557734679216089595904*w)-2=
      12007571000174164963+19673204037648268787712*w by omega]
  dsimp [Prog.at] at l r
  rw [l,r]
  change 1202112935365946908+1969541804367222465762*w ≠
    400704311788648969+656513934789074155254*w
  omega

theorem outsideOldGuard (w : Nat) : ¬Shadow1175Inverse1607.Guard (80+131072*w) := by
  rintro ⟨h,b,e,H⟩
  cases h with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at e H
    exact oldHitFails w (e ▸ H)
  | succ h =>
    rw [zForm,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 4 b,←Nat.mul_assoc] at e
    omega

end Shadow1175DifferenceFourProgression
