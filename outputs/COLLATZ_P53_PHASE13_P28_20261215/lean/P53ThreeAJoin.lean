import P53ThreeGD
import P53ThreeCommonBooks
import P53ThreeA0
import P53ThreeA1
import P53ThreeE1

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals

set_option maxHeartbeats 3000000

def x (n : Nat) := 2731+4096*n
def y (n : Nat) := 683+4096*n
def side (n : Nat) := 341+2048*n
def back (n : Nat) := 121+729*n

theorem downLeft (n : Nat) : Down (x n) (g n) := by
  have hx : weight (x n)=1048576 := by
    have h : (x n)%2048=683 := by unfold x; omega
    simp [weight,h]
  have hg : weight (g n)=4096 := by
    have h : (g n)%2048=1365 := by unfold g; omega
    have na : (g n)%2048≠683 := by omega
    simp [weight,na,h]
  unfold Down rank
  rw [hx,hg]
  unfold x g
  omega

theorem transferLeft (n : Nat) (ih : IH (x n)) : Transfer (x n) := by
  have ihg : IH (g n) := by
    intro j uj hj
    exact ih j uj (comp (downLeft n) hj)
  have pg := transferG n ihg
  intro hx
  have hg := (meeting (C00P00 n) (C00P01 n)).mp hx
  exact (meeting (C00P02 n) (C00P03 n)).mp (pg hg)

theorem sideSafe (n : Nat) (h3 : n%3≠0) (h27 : n%27≠2) : Safe (side n) := by
  unfold Safe side
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals omega

theorem downRightSide (n : Nat) (safe : Safe (side n)) : Down (y n) (side n) := by
  have hy : weight (y n)=1048576 := by
    have h : (y n)%2048=683 := by unfold y; omega
    simp [weight,h]
  have hs := weightOne safe
  unfold Down rank
  rw [hy,hs]
  unfold y side
  omega

theorem rightFromSideBack (n : Nat) (ps : Transfer (side n))
    (pb : Transfer (back n)) : Transfer (y n) := by
  intro hx
  have hs := (meeting (C01P00 n) (C01P01 n)).mp hx
  have hb := (meeting (C01P02 n) (C01P03 n)).mp (ps hs)
  exact (meeting (C01P04 n) (C01P05 n)).mp (pb hb)

end P53Three
