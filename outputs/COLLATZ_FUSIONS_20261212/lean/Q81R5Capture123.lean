import Q81R5Historical
namespace CollatzCharacterBridge.Q81R5Capture123
open StagedCylinder Q81R5Historical A2SecondSwitchWordCompiler A2CertifiedLanding
def k (j : Nat) := 61441+2^22*j
def cutR (j : Nat) := 678702676753581857029444678139785553732555819653+46331661452253902045000708642413931039513468534784*j
def target (j : Nat) := 45297935609743759806011825900015594665927111133+3092265124392067986218766778593727636212645132006*j
def source (j : Nat) := 30198623739829173204007883933343729777284740755+2061510082928045324145844519062485090808430088004*j
def word : List Nat := [1,1,3,2,4,2,1,2,1,2,3]
theorem slopeY (j : Nat) : Y (k j)=1072517810178499724688505170393735196021816603895+2^23*3^90*j := by unfold Y k; omega
theorem margins (j : Nat) : 0<source j ∧ source j<N (k j) ∧ N (k j)<target j ∧
    243*N (k j)<16*cutR j ∧ 16*cutR j<256*N (k j) := by
  unfold source N k target cutR
  omega
theorem sourceFormula (j : Nat) : 16384*source j=729*cutR j+2883 := by unfold source cutR; omega
theorem tail (j : Nat) : Segment (Y (k j)) (target j) 11 22 3398867 := by
  have yp : 0<Y (k j) := by rw [slopeY]; omega
  have zp : 0<target j := by unfold target; omega
  have zo : target j%2=1 := by unfold target; omega
  have book : 2^total word*target j=3^word.length*Y (k j)+cost word := by
    rw [slopeY]
    change 2^22*target j=3^11*(1072517810178499724688505170393735196021816603895+2^23*3^90*j)+3398867
    unfold target
    omega
  exact compile_word word yp (phases (k j)).2.2 zp zo (by simp [word,ValWord]) book
theorem whole (j : Nat) : Segment (N (k j)) (target j) 101 160 15031089993031850515962306216203925650010174512627 :=
  compose (history (k j)).2 (tail j)
theorem small (j : Nat) : Segment (source j) (target j) 1 1 1 := by
  have zp : 0<target j := by unfold target; omega
  have zo : target j%2=1 := by unfold target; omega
  have so : source j%2=1 := by unfold source; omega
  have book : 2^total [1]*target j=3^([1] : List Nat).length*source j+cost [1] := by
    change 2*target j=3*source j+1
    unfold source target
    omega
  exact compile_word [1] (margins j).1 so zp zo (by simp [ValWord]) book
theorem paid (j : Nat) : PaidMeeting (N (61441+2^22*j)) := by
  have so : source j%2=1 := by unfold source; omega
  have zo : target j%2=1 := by unfold target; omega
  have zp : 0<target j := by unfold target; omega
  exact ⟨source j,target j,101,160,_,1,1,1,(margins j).1,so,(margins j).2.1,zp,zo,whole j,small j⟩
end CollatzCharacterBridge.Q81R5Capture123

