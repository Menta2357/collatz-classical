import Phase829Complete

namespace Phase829Even
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

/-- The intermediate index can be even. Its transfer must be supplied locally. -/
theorem transport {a e l r n₁ n₂ m₁ m₂ o₁ o₂ p₁ p₂ c₁ c₂ d₁ d₂ : Nat}
    {w₁ w₂ v₁ v₂ : String}
    (ax : Path (X a) n₁ l o₁ c₁ w₁)
    (ex : Path (X e) n₂ l o₂ c₂ w₂)
    (ey : Path (Y e) m₁ r p₁ d₁ v₁)
    (ay : Path (Y a) m₂ r p₂ d₂ v₂)
    (pe : Transfer e) : Transfer a := by
  intro hx
  have heX := (P53Three.meeting ax ex).mp hx
  have heY := pe heX
  exact (P53Three.meeting ey ay).mp heY

def a (v : Nat) := 2698045+3538944*v
def e (v : Nat) := 160064+209952*v

theorem ax (v : Nat) : Path (X (a v)) 14 (360146+472392*v) 6 6191 "OEOOEOEEEEOOEE" := by
  have book : Path 8094137 14 360146 6 6191 "OEOOEOEEEEOOEE" := by
    unfold Path; decide +kernel
  rw [show X (a v)=8094137+10616832*v by unfold X a; omega]
  exact liftAffine (z:=648) book (by decide) (by decide) v

theorem ex (v : Nat) : Path (X (e v)) 2 (360146+472392*v) 1 2 "EO" := by
  have book : Path 480194 2 360146 1 2 "EO" := by
    unfold Path; decide +kernel
  rw [show X (e v)=480194+629856*v by unfold X e; omega]
  exact liftAffine (z:=157464) book (by decide) (by decide) v

theorem ey (v : Nat) : Path (Y (e v)) 0 (4321748+5668704*v) 0 0 "" := by
  have book : Path 4321748 0 4321748 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (e v)=4321748+5668704*v by unfold Y e; omega]
  exact liftAffine (z:=5668704) book (by decide) (by decide) v

theorem ay (v : Nat) : Path (Y (a v)) 12 (4321748+5668704*v) 5 1703 "OOEEEOEEOOEE" := by
  have book : Path 72847235 12 4321748 5 1703 "OOEEEOEEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (a v)=72847235+95551488*v by unfold Y a; omega]
  exact liftAffine (z:=23328) book (by decide) (by decide) v

/-- P(e) is proved from two external leaves; no Live premise is used for even e. -/
theorem transfer_even (rest : Phase829.Rest829) (v : Nat) : Transfer (a v) :=
  transport (ax v) (ex v) (ey v) (ay v)
    (Phase829Routes.transfer_even rest v)

theorem even_index (v : Nat) : (e v)%2=0 := by unfold e; omega

end Phase829Even
