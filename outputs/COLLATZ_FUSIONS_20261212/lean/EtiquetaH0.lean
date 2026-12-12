import CoberturaInverted

namespace EtiquetaH0

open CollatzCharacterBridge TerrasClock

def origin (p : Nat) := 18351691769+293534171136*p
def target (p : Nat) := 653978981+10460353203*p

theorem same_index (p : Nat) :
    origin p = CoberturaInverted.Y (679692287+10871635968*p) := by
  unfold origin CoberturaInverted.Y
  omega

-- One physical word: OEOOEOOEOOEEE / OOEE / OOOEEE / EOEO.
private theorem base_book :
    orbit 18351691769 27 = 653978981 ∧
    oddCount 18351691769 27 = 14 ∧ additive 18351691769 27 = 160893007 := by
  decide

theorem historical_book (p : Nat) :
    orbit (origin p) 27 = target p ∧
    oddCount (origin p) 27 = 14 ∧ additive (origin p) 27 = 160893007 := by
  have entry : origin p = 18351691769+2^27*(2187*p) := by unfold origin; omega
  obtain ⟨atBase,count,cost⟩ := base_book
  obtain ⟨atLift,countLift,costLift⟩ := CoberturaInverted.cylinder 18351691769 27 (2187*p)
  rw [← entry] at atLift countLift costLift
  refine ⟨?_,countLift.trans count,costLift.trans cost⟩
  rw [atLift, atBase, count, target, ← Nat.mul_assoc]

theorem smaller_label (p : Nat) :
    0 < target p ∧ target p < origin p ∧ target p % 27 = 20 := by
  unfold target origin
  constructor
  · omega
  · constructor <;> omega

theorem excludes_minimal_label (p : Nat)
    (smaller : ∀ x, 0<x → x<origin p → x%27=20 → CoberturaInverted.Converges x) :
    CoberturaInverted.Converges (origin p) := by
  obtain ⟨pos,price,phase⟩ := smaller_label p
  apply (CoberturaInverted.converges_shift (origin p) 27).mp
  rw [(historical_book p).1]
  exact smaller _ pos price phase

end EtiquetaH0
