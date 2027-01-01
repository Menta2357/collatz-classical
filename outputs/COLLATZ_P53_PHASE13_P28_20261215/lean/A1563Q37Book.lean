import A1563Q37Short

namespace A1563Q37

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)

/-- Physical clock, odd steps, and additive term, with the word certified by its pieces. -/
def Book (x n y o cost : Nat) : Prop :=
  orbit x n=y ∧ oddCount x n=o ∧ additive x n=cost

theorem bookCompose {x y z p q op oq bp bq : Nat} {word : String}
    (head : Path x p y op bp word) (tail : Book y q z oq bq) :
    Book x (p+q) z (op+oq) (3^oq*bp+2^p*bq) := by
  rcases head with ⟨hx,ho,hb,_⟩
  rcases tail with ⟨ty,to,tb⟩
  unfold Book
  refine ⟨?_,?_,?_⟩
  · rw [orbit_add,hx,ty]
  · rw [oddCount_add,hx,ho,to]
  · rw [additive_add,hx,hb,to,tb]

end A1563Q37
