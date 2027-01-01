import K2VecinosS4

namespace Base65Odd1

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (Remaining0 outside liftAffine)
set_option maxRecDepth 8192

def a (j : Nat) := 632+1296*j
def u (j : Nat) := 36000+73728*j
def v (j : Nat) := 15187+31104*j
def first (j : Nat) := 1424+2916*j
def middle (j : Nat) := 76889+157464*j
def last (j : Nat) := 9611+19683*j

theorem originalX (j : Nat) : Path (X (a j)) 2 (first j) 1 2 "EO" := by
  have book : Path 1898 2 1424 1 2 "EO" := by unfold Path; decide +kernel
  rw [show X (a j) = 1898+3888*j by unfold X a; omega,
      show first j = 1424+2916*j by rfl]
  exact liftAffine (z:=972) book (by decide) (by decide) j

theorem firstX (j : Nat) : Path (X (u j)) 11 (first j) 3 298 "EOEOEEEEOEE" := by
  have book : Path 108002 11 1424 3 298 "EOEOEEEEOEE" := by unfold Path; decide +kernel
  rw [show X (u j) = 108002+221184*j by unfold X u; omega,
      show first j = 1424+2916*j by rfl]
  exact liftAffine (z:=108) book (by decide) (by decide) j

theorem firstY (j : Nat) : Path (Y (u j)) 10 (middle j) 4 716 "EEOEEOOOEE" := by
  have book : Path 972020 10 76889 4 716 "EEOEEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (u j) = 972020+1990656*j by unfold Y u; omega,
      show middle j = 76889+157464*j by rfl]
  exact liftAffine (z:=1944) book (by decide) (by decide) j

theorem secondX (j : Nat) : Path (X (v j)) 4 (middle j) 3 23 "OOEO" := by
  have book : Path 45563 4 76889 3 23 "OOEO" := by unfold Path; decide +kernel
  rw [show X (v j) = 45563+93312*j by unfold X v; omega,
      show middle j = 76889+157464*j by rfl]
  exact liftAffine (z:=5832) book (by decide) (by decide) j

theorem secondY (j : Nat) : Path (Y (v j)) 7 (last j) 1 1 "OEEEEEE" := by
  have book : Path 410069 7 9611 1 1 "OEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (v j) = 410069+839808*j by unfold Y v; omega,
      show last j = 9611+19683*j by rfl]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem originalY (j : Nat) : Path (Y (a j)) 4 (last j) 2 20 "EEOO" := by
  have book : Path 17084 4 9611 2 20 "EEOO" := by unfold Path; decide +kernel
  rw [show Y (a j) = 17084+34992*j by unfold Y a; omega,
      show last j = 9611+19683*j by rfl]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem firstSource (rem : Remaining0) (j : Nat) : Transfer (u j) := by
  apply outside rem
  · exact ⟨1,18001+36864*j,by decide,by omega,by unfold u; omega⟩
  · unfold u
    refine ⟨by omega, by omega, ?_⟩
    rintro (⟨b,k,d,eq,guard,_⟩ | ⟨b,_,_,eq,_,_⟩)
    · rw [Nat.mul_assoc] at guard
      omega
    · omega
  · unfold u
    omega

theorem secondSource (rem : Remaining0) (j : Nat) : Transfer (v j) := by
  apply outside rem
  · exact ⟨0,v j+2,by decide,by unfold v; omega,by simp⟩
  · unfold v
    refine ⟨by omega, by omega, ?_⟩
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold v
    omega

theorem transferFamily (rem : Remaining0) (j : Nat) : Transfer (632+1296*j) := by
  change Transfer (a j)
  intro hx
  have firstHit := (converges_shift _ 2).mpr hx
  rw [(originalX j).1] at firstHit
  have xu : Converges (X (u j)) :=
    (converges_shift _ 11).mp (by rwa [(firstX j).1])
  have middleHit := (converges_shift _ 10).mpr (firstSource rem j xu)
  rw [(firstY j).1] at middleHit
  have xv : Converges (X (v j)) :=
    (converges_shift _ 4).mp (by rwa [(secondX j).1])
  have lastHit := (converges_shift _ 7).mpr (secondSource rem j xv)
  rw [(secondY j).1] at lastHit
  exact (converges_shift _ 4).mp (by rwa [(originalY j).1])

end Base65Odd1
