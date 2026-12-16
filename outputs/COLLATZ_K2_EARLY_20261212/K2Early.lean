import CollatzResidualBase0W768Complete

namespace K2Early

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (Remaining0 outside liftAffine)

def a (p : Nat) := 632+20736*p
def v (p : Nat) := 843+27648*p
def A (p : Nat) := 1424+46656*p
def B (p : Nat) := 16220+531441*p

theorem leftX (p : Nat) : Path (X (a p)) 2 (A p) 1 2 "EO" := by
  have book : Path 1898 2 1424 1 2 "EO" := by unfold Path; decide +kernel
  rw [show X (a p) = 1898+62208*p by unfold X a; omega,
      show A p = 1424+46656*p by rfl]
  exact liftAffine (z:=15552) book (by decide) (by decide) p

theorem rightX (p : Nat) : Path (X (v p)) 4 (A p) 2 5 "OOEE" := by
  have book : Path 2531 4 1424 2 5 "OOEE" := by unfold Path; decide +kernel
  rw [show X (v p) = 2531+82944*p by unfold X v; omega,
      show A p = 1424+46656*p by rfl]
  exact liftAffine (z:=5184) book (by decide) (by decide) p

theorem leftY (p : Nat) : Path (Y (a p)) 8 (B p) 5 908 "EEOOOOEO" := by
  have book : Path 17084 8 16220 5 908 "EEOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (a p) = 17084+559872*p by unfold Y a; omega,
      show B p = 16220+531441*p by rfl]
  exact liftAffine (z:=2187) book (by decide) (by decide) p

theorem rightY (p : Nat) : Path (Y (v p)) 10 (B p) 6 1931 "OEEOOOOOEE" := by
  have book : Path 22781 10 16220 6 1931 "OEEOOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (v p) = 22781+746496*p by unfold Y v; omega,
      show B p = 16220+531441*p by rfl]
  exact liftAffine (z:=729) book (by decide) (by decide) p

theorem source (rem : Remaining0) (p : Nat) : Transfer (v p) := by
  apply outside rem
  · exact ⟨0, v p+2, by decide, by unfold v; omega, by simp⟩
  · unfold v
    refine ⟨by omega, by omega, ?_⟩
    rintro (⟨j,_,_,eq,_,_⟩ | ⟨j,_,_,eq,_,_⟩) <;> omega
  · unfold v
    omega

theorem transferFamily (rem : Remaining0) (p : Nat) : Transfer (632+20736*p) := by
  change Transfer (a p)
  intro hx
  have ha0 := (converges_shift _ 2).mpr hx
  have ha : Converges (A p) := by rwa [(leftX p).1] at ha0
  have hv : Converges (X (v p)) :=
    (converges_shift _ 4).mp (by rwa [(rightX p).1])
  have hb0 := (converges_shift _ 10).mpr (source rem p hv)
  have hb : Converges (B p) := by rwa [(rightY p).1] at hb0
  exact (converges_shift _ 8).mp (by rwa [(leftY p).1])

theorem originalIndex_eq (t : Nat) : Base65K2.originalIndex t = 632+20736*(18+27648*t) := by
  have eq := Base65K2.inputValue t
  unfold Y at eq
  omega

theorem transferOriginal (rem : Remaining0) (t : Nat) :
    Transfer (Base65K2.originalIndex t) := by
  rw [originalIndex_eq]
  exact transferFamily rem (18+27648*t)

end K2Early
