import R370GlobalRegion
namespace R370RationalCenterSwap
open CollatzCharacterBridge.CoberturaInverted R370GlobalLeastHard
open TerrasClock (orbit)
open K2Delayed (affine slope)

def origin (v : Nat) := 8261631+8957952*v
def source (v : Nat) := 7736543+8388608*v

theorem lower (v : Nat) : source v<origin v := by unfold source origin; omega

theorem swapped (v : Nat) : orbit (X (source v)) 11=Y (origin v) ∧
    orbit (Y (source v)) 11=X (origin v) := by
  have ax : X (source v)=X 7736543+(3*8388608)*v := by unfold X source; ring
  have ay : Y (source v)=Y 7736543+(27*8388608)*v := by unfold Y source; ring
  have bx : X (origin v)=X 8261631+(3*8957952)*v := by unfold X origin; ring
  have by' : Y (origin v)=Y 8261631+(27*8957952)*v := by unfold Y origin; ring
  rw [ax,ay,bx,by',affine _ _ _ _ (by decide),affine _ _ _ _ (by decide)]
  have he : orbit (X 7736543) 11=Y 8261631 ∧ orbit (Y 7736543) 11=X 8261631 := by decide +kernel
  have hs : slope (X 7736543) (3*8388608) 11=27*8957952 ∧
      slope (Y 7736543) (27*8388608) 11=3*8957952 := by decide +kernel
  rw [he.1,he.2,hs.1,hs.2]
  exact ⟨rfl,rfl⟩

theorem hard_selector (v : Nat) (h : Hard (origin v)) : Hard (source v) := by
  intro good
  have a : Joined (X (origin v)) (Y (source v)) := ⟨0,11,(swapped v).2.symm⟩
  have b : Joined (X (source v)) (Y (origin v)) := ⟨11,0,(swapped v).1⟩
  exact h (joinedTrans a (joinedTrans (joinedSymm good) b))

theorem excludes_least (v : Nat) (ih : ∀ j<origin v,¬Hard j) : ¬Hard (origin v) :=
  fun h=>ih _ (lower v) (hard_selector v h)
end R370RationalCenterSwap
