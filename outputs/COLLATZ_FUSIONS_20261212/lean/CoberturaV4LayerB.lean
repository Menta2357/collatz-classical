import CoberturaV4Kernel

namespace CollatzCharacterBridge.CoberturaV4LayerB

open CoberturaV4Kernel (Affine Move run run_sound Y C IH Region even_seven)

set_option maxHeartbeats 850000

/-- Layer A, used at the same or a lower boundary, with the original
induction and convergence-region hypotheses. -/
def LayerAAt (v : Nat) : Prop :=
  ∀ z : Nat, 81 ∣ z → 256*(z/27)+4 ≤ v → IH v → Region v → C (2*z+1)

private def parameter (base span : Nat) : Affine :=
  ⟨256*base+4, 256*span⟩

private def start (base span : Nat) : Affine :=
  ⟨27*(256*base+4)+20, 27*(256*span)⟩

private theorem parameter_eval (base span n : Nat) :
    (parameter base span).eval n = 256*(base+span*n)+4 := by
  simp only [parameter, Affine.eval, Nat.mul_assoc]
  omega

private theorem start_eval (base span n : Nat) :
    (start base span).eval n = Y (256*(base+span*n)+4) := by
  simp only [start, Affine.eval, Y, CoberturaInverted.Y, Nat.mul_assoc]
  omega

private theorem throughRegion {base span : Nat} {terminal : Affine} {word : List Move}
    (walk : run (parameter base span) (start base span) word = some terminal)
    (bound : ∀ n, 0<terminal.eval n ∧ 171*(terminal.eval n+1)<256*(base+span*n)+4)
    (n : Nat) (smaller : IH (256*(base+span*n)+4)) (region : Region (256*(base+span*n)+4)) :
    C (Y (256*(base+span*n)+4)) := by
  obtain ⟨positive,lower⟩ := bound n
  have reached := run_sound walk n ((parameter_eval base span n).symm ▸ smaller)
      (region (terminal.eval n) positive lower)
  simpa only [start_eval] using reached

private theorem throughLayerA {base span : Nat} {terminal z : Affine} {word : List Move}
    (walk : run (parameter base span) (start base span) word = some terminal)
    (shape : ∀ n, terminal.eval n = 2*z.eval n+1)
    (divisible : ∀ n, 81 ∣ z.eval n)
    (bound : ∀ n, 256*(z.eval n/27)+4≤256*(base+span*n)+4)
    (n : Nat) (smaller : IH (256*(base+span*n)+4)) (region : Region (256*(base+span*n)+4))
    (layerA : LayerAAt (256*(base+span*n)+4)) :
    C (Y (256*(base+span*n)+4)) := by
  have ending : C (terminal.eval n) :=
    (shape n).symm ▸ layerA (z.eval n) (divisible n) (bound n) smaller region
  have reached := run_sound walk n ((parameter_eval base span n).symm ▸ smaller) ending
  simpa only [start_eval] using reached

private def initial : List Move := [.E, .E, .E, .E, .E, .E, .E]

private theorem atZero : C (Y 4) :=
  (even_seven 0).mpr ⟨0,rfl⟩

private theorem atMultipleThree (m : Nat) (multiple : 3 ∣ m)
    (smaller : IH (256*m+4)) (region : Region (256*m+4))
    (layerA : LayerAAt (256*m+4)) : C (Y (256*m+4)) := by
  obtain ⟨k,multiple⟩ := multiple
  have div : 81 ∣ 27*m := ⟨k,by omega⟩
  have reduced : 256*(27*m/27)+4≤256*m+4 := by omega
  have h := layerA (27*m) div reduced smaller region
  exact (even_seven m).mpr ((show (2*(27*m)+1)=54*m+1 by omega) ▸ h)

private def lowFirst : List Move := initial ++ [.e, .o, .e, .P, .E, .E, .E, .E]

private def lowerLayer : List Move := initial ++ [.O, .E]

private def lowSecond : List Move := initial ++ [.O, .O, .E, .O, .P, .o, .P]

private def lowThird : List Move := initial ++ [.O, .e, .e, .o, .e, .e, .P, .E, .O, .P, .E, .E, .E]

private def lowTwentyFive : List Move := initial ++ [.O, .O, .O, .E, .O, .P, .o, .e, .P, .E]

private def lowFortyNine : List Move := initial ++ [.O, .O, .O, .E, .E, .P, .e, .e, .P, .E]

private def lowerOne : List Move := initial ++ [.O, .O, .O, .E, .E, .P, .e, .e, .P, .E, .O, .E]


/-- The Layer B decomposition for all parameters of the form v = 256m+4. Every use of the
induction hypothesis is on a strictly smaller parameter. -/
theorem convergesRight (m : Nat) (smaller : IH (256*m+4))
    (region : Region (256*m+4)) (layerA : LayerAAt (256*m+4)) : C (Y (256*m+4)) := by
  by_cases zero : m=0
  · subst m
    exact atZero
  by_cases multiple : 3 ∣ m
  · exact atMultipleThree m multiple smaller region layerA
  have mod3 : m%3≠0 := fun h => multiple (Nat.dvd_of_mod_eq_zero h)
  have reduce3 : (m%24)%3=m%3 := Nat.mod_mod_of_dvd m (by decide : 3∣24)
  have phase : m%24=1 ∨ m%24=2 ∨ m%24=4 ∨ m%24=5 ∨ m%24=7 ∨ m%24=8 ∨ m%24=10 ∨ m%24=11 ∨ m%24=13 ∨ m%24=14 ∨ m%24=16 ∨ m%24=17 ∨ m%24=19 ∨ m%24=20 ∨ m%24=22 ∨ m%24=23 := by omega
  rcases phase with phase | phase | phase | phase | phase | phase | phase | phase | phase | phase | phase | phase | phase | phase | phase | phase
  · have reduce24 : (m%192)%24=m%24 := Nat.mod_mod_of_dvd m (by decide : 24∣192)
    have reduce48 : (m%192)%48=m%48 := Nat.mod_mod_of_dvd m (by decide : 48∣192)
    have reduce96 : (m%192)%96=m%96 := Nat.mod_mod_of_dvd m (by decide : 96∣192)
    have finer : m%48=25 ∨ m%96=49 ∨ m%192=97 ∨ m%192=1 := by omega
    rcases finer with finer | finer | finer | finer
    · obtain ⟨n,rfl⟩ : ∃ n, m=25+48*n := ⟨m/48,by omega⟩
      exact throughRegion (base := 25) (span := 48) (terminal := ⟨28,54⟩)
          (word := lowTwentyFive) (by decide) (by intro n; simp only [Affine.eval]; omega)
          n smaller region
    · obtain ⟨n,rfl⟩ : ∃ n, m=49+96*n := ⟨m/96,by omega⟩
      exact throughRegion (base := 49) (span := 96) (terminal := ⟨55,108⟩)
          (word := lowFortyNine) (by decide) (by intro n; simp only [Affine.eval]; omega)
          n smaller region
    · obtain ⟨n,rfl⟩ : ∃ n, m=97+192*n := ⟨m/192,by omega⟩
      exact throughRegion (base := 97) (span := 192) (terminal := ⟨109,216⟩)
          (word := lowFortyNine) (by decide) (by intro n; simp only [Affine.eval]; omega)
          n smaller region
    · obtain ⟨n,rfl⟩ : ∃ n, m=1+192*n := ⟨m/192,by omega⟩
      exact throughLayerA (base := 1) (span := 192) (terminal := ⟨1,162⟩)
          (z := ⟨0,81⟩) (word := lowerOne) (by decide)
          (by intro n; simp only [Affine.eval]; omega)
          (by intro n; exact ⟨n, by simp only [Affine.eval]; omega⟩)
          (by intro n; simp only [Affine.eval]; omega) n smaller region layerA
  · obtain ⟨n,rfl⟩ : ∃ n, m=2+24*n := ⟨m/24,by omega⟩
    exact throughRegion (base := 2) (span := 24) (terminal := ⟨2,24⟩)
      (word := lowFirst) (by decide) (by intro n; simp only [Affine.eval]; omega)
      n smaller region
  · obtain ⟨n,rfl⟩ : ∃ n, m=4+24*n := ⟨m/24,by omega⟩
    exact throughLayerA (base := 4) (span := 24) (terminal := ⟨163,972⟩)
      (z := ⟨81,486⟩) (word := lowerLayer) (by decide)
      (by intro n; simp only [Affine.eval]; omega)
      (by intro n; exact ⟨1+6*n, by simp only [Affine.eval]; omega⟩)
      (by intro n; simp only [Affine.eval]; omega) n smaller region layerA
  · obtain ⟨n,rfl⟩ : ∃ n, m=5+24*n := ⟨m/24,by omega⟩
    exact throughRegion (base := 5) (span := 24) (terminal := ⟨5,24⟩)
      (word := lowFirst) (by decide) (by intro n; simp only [Affine.eval]; omega)
      n smaller region
  · obtain ⟨n,rfl⟩ : ∃ n, m=7+24*n := ⟨m/24,by omega⟩
    exact throughRegion (base := 7) (span := 24) (terminal := ⟨5,18⟩)
      (word := lowSecond) (by decide) (by intro n; simp only [Affine.eval]; omega)
      n smaller region
  · obtain ⟨n,rfl⟩ : ∃ n, m=8+24*n := ⟨m/24,by omega⟩
    exact throughLayerA (base := 8) (span := 24) (terminal := ⟨325,972⟩)
      (z := ⟨162,486⟩) (word := lowerLayer) (by decide)
      (by intro n; simp only [Affine.eval]; omega)
      (by intro n; exact ⟨2+6*n, by simp only [Affine.eval]; omega⟩)
      (by intro n; simp only [Affine.eval]; omega) n smaller region layerA
  · obtain ⟨n,rfl⟩ : ∃ n, m=10+24*n := ⟨m/24,by omega⟩
    exact throughRegion (base := 10) (span := 24) (terminal := ⟨10,24⟩)
      (word := lowThird) (by decide) (by intro n; simp only [Affine.eval]; omega)
      n smaller region
  · obtain ⟨n,rfl⟩ : ∃ n, m=11+24*n := ⟨m/24,by omega⟩
    exact throughRegion (base := 11) (span := 24) (terminal := ⟨11,24⟩)
      (word := lowFirst) (by decide) (by intro n; simp only [Affine.eval]; omega)
      n smaller region
  · obtain ⟨n,rfl⟩ : ∃ n, m=13+24*n := ⟨m/24,by omega⟩
    exact throughRegion (base := 13) (span := 24) (terminal := ⟨13,24⟩)
      (word := lowThird) (by decide) (by intro n; simp only [Affine.eval]; omega)
      n smaller region
  · obtain ⟨n,rfl⟩ : ∃ n, m=14+24*n := ⟨m/24,by omega⟩
    exact throughRegion (base := 14) (span := 24) (terminal := ⟨14,24⟩)
      (word := lowFirst) (by decide) (by intro n; simp only [Affine.eval]; omega)
      n smaller region
  · obtain ⟨n,rfl⟩ : ∃ n, m=16+24*n := ⟨m/24,by omega⟩
    exact throughLayerA (base := 16) (span := 24) (terminal := ⟨649,972⟩)
      (z := ⟨324,486⟩) (word := lowerLayer) (by decide)
      (by intro n; simp only [Affine.eval]; omega)
      (by intro n; exact ⟨4+6*n, by simp only [Affine.eval]; omega⟩)
      (by intro n; simp only [Affine.eval]; omega) n smaller region layerA
  · obtain ⟨n,rfl⟩ : ∃ n, m=17+24*n := ⟨m/24,by omega⟩
    exact throughRegion (base := 17) (span := 24) (terminal := ⟨17,24⟩)
      (word := lowFirst) (by decide) (by intro n; simp only [Affine.eval]; omega)
      n smaller region
  · obtain ⟨n,rfl⟩ : ∃ n, m=19+24*n := ⟨m/24,by omega⟩
    exact throughRegion (base := 19) (span := 24) (terminal := ⟨19,24⟩)
      (word := lowThird) (by decide) (by intro n; simp only [Affine.eval]; omega)
      n smaller region
  · obtain ⟨n,rfl⟩ : ∃ n, m=20+24*n := ⟨m/24,by omega⟩
    exact throughLayerA (base := 20) (span := 24) (terminal := ⟨811,972⟩)
      (z := ⟨405,486⟩) (word := lowerLayer) (by decide)
      (by intro n; simp only [Affine.eval]; omega)
      (by intro n; exact ⟨5+6*n, by simp only [Affine.eval]; omega⟩)
      (by intro n; simp only [Affine.eval]; omega) n smaller region layerA
  · obtain ⟨n,rfl⟩ : ∃ n, m=22+24*n := ⟨m/24,by omega⟩
    exact throughRegion (base := 22) (span := 24) (terminal := ⟨22,24⟩)
      (word := lowThird) (by decide) (by intro n; simp only [Affine.eval]; omega)
      n smaller region
  · obtain ⟨n,rfl⟩ : ∃ n, m=23+24*n := ⟨m/24,by omega⟩
    exact throughRegion (base := 23) (span := 24) (terminal := ⟨17,18⟩)
      (word := lowSecond) (by decide) (by intro n; simp only [Affine.eval]; omega)
      n smaller region

end CollatzCharacterBridge.CoberturaV4LayerB
