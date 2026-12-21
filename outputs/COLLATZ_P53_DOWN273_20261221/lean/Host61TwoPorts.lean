import Host61RankReturn
namespace Host61TwoPorts
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open Host61RankReturn (A B C)
set_option maxHeartbeats 150000000

def ReplacedPhase (i : Nat) : Prop :=
  i%2048 ∈ ([1107,295,109,61,627,567,141,619,345,415,2009] : List Nat)

theorem no_return_B (t : Nat) : ¬ReplacedPhase (B t) := by
  have h : B t % 2048 = 167 := by unfold B; omega
  unfold ReplacedPhase
  rw [h]
  decide

theorem no_return_C (t : Nat) : ¬ReplacedPhase (C t) := by
  have h : C t % 2048 = 1021 := by unfold C; omega
  unfold ReplacedPhase
  rw [h]
  decide

theorem from_two (t : Nat) (pb : Transfer (B t)) (pc : Transfer (C t)) :
    Transfer (A t) := by
  have e0 := shift_meet (xp ⟨64854660759613,712483534798848⟩) 30
    (xp ⟨1082131523751,11888133931008⟩) 13 (by decide +kernel) t
  have e1 := shift_meet (yp ⟨1082131523751,11888133931008⟩) 13
    (xp ⟨1351138765821,14843406974976⟩) 26 (by decide +kernel) t
  have e2 := shift_meet (yp ⟨1351138765821,14843406974976⟩) 22
    (yp ⟨64854660759613,712483534798848⟩) 26 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  rw [yp_at,xp_at] at e1
  rw [yp_at,yp_at] at e2
  exact fun hx => e2 (pc (e1 (pb (e0 hx))))

#print axioms no_return_B
#print axioms no_return_C
#print axioms from_two
end Host61TwoPorts
