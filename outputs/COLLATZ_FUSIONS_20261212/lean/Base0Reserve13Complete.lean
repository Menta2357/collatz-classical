import Base0SevenSelector
namespace Base0Reserve13Complete
open Base0SevenReserve CollatzCharacterBridge.CoberturaInverted Base0Orders10To12 Base0Regional574 Base0Variable620 Base0Early620 VecinosResiduals
abbrev t := Family8.t
def a (j : Nat) := 4562568056374+15045919506432*j
def b (j : Nat) := 500128619092+1649267441664*j
theorem prices (j : Nat) : b j<a j ∧ a j<w (t j) := by unfold b a w t Family8.t; omega
theorem aBase (j : Nat) : LowRank (a j) ∧ Eligible0 (a j) := by
  have facts : a j%4=2 ∧ (a j+1)%3=2 ∧ (a j+1)%8192=3639 := by unfold a; omega
  refine ⟨⟨3,570321007047+1880739938304*j,by decide,by omega,by unfold a; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem bBase (j : Nat) : LowRank (b j) ∧ Eligible0 (b j) := by
  have facts : b j%4=0 ∧ (b j+1)%3=2 ∧ (b j+1)%8192=6741 := by unfold b; omega
  refine ⟨⟨1,250064309547+824633720832*j,by decide,by omega,by unfold b; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,res,phase⟩ | ⟨a,k,c,f,_,_⟩)
    · unfold b at f
      cases k with
      | zero => simp at res phase; omega
      | succ k =>
        have eq : 2*4^(k+1)*c=8*(4^k*c) := by rw [Nat.pow_succ]; change 2*(4^k*4)*c=(2*4)*(4^k*c); ac_rfl
        rw [eq] at res
        omega
    · omega
theorem XW (j : Nat) : Path (X (w (t j))) 24 (3421926042281+11284439629824*j) 13 120098366 "EOOEOOEOOEOEEEOEEEEOOOOO" := by
  have base : Path 36009260574710 24 3421926042281 13 120098366 "EOOEOOEOOEOEEEOEEEEOOOOO" := by unfold Path; decide +kernel
  rw [show X (w (t j))=36009260574710+2^24*(7077888*j) by unfold X w t Family8.t; omega,
      show 3421926042281+11284439629824*j=3421926042281+3^13*(7077888*j) by omega]
  exact liftPath base _
theorem Xa (j : Nat) : Path (X (a j)) 2 (3421926042281+11284439629824*j) 0 0 "EE" := by
  have base : Path 13687704169124 2 3421926042281 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (a j)=13687704169124+2^2*(11284439629824*j) by unfold X a; omega,
      show 3421926042281+11284439629824*j=3421926042281+3^0*(11284439629824*j) by omega]
  exact liftPath base _
theorem Ya (j : Nat) : Path (Y (a j)) 9 (2165437573631+7140934453248*j) 2 10 "EOOEEEEEE" := by
  have base : Path 123189337522118 9 2165437573631 2 10 "EOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (a j)=123189337522118+2^9*(793437161472*j) by unfold Y a; omega,
      show 2165437573631+7140934453248*j=2165437573631+3^2*(793437161472*j) by omega]
  exact liftPath base _
theorem Xb (j : Nat) : Path (X (b j)) 28 (2165437573631+7140934453248*j) 18 1844091794 "EOOOOOOOEEOEOOEOOEOOEOEEEOOO" := by
  have base : Path 1500385857278 28 2165437573631 18 1844091794 "EOOOOOOOEEOEOOEOOEOOEOEEEOOO" := by unfold Path; decide +kernel
  rw [show X (b j)=1500385857278+2^28*(18432*j) by unfold X b; omega,
      show 2165437573631+7140934453248*j=2165437573631+3^18*(18432*j) by omega]
  exact liftPath base _
theorem Yb (j : Nat) : Path (Y (b j)) 10 (3204437372921+10567230160896*j) 5 3632 "EEEEOOOOEO" := by
  have base : Path 13503472715504 10 3204437372921 5 3632 "EEEEOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (b j)=13503472715504+2^10*(43486543872*j) by unfold Y b; omega,
      show 3204437372921+10567230160896*j=3204437372921+3^5*(43486543872*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 13 (3204437372921+10567230160896*j) 4 5080 "EEEOEEEEOOOEE" := by
  have base : Path 324083345172392 13 3204437372921 4 5080 "EEEOEEEEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=324083345172392+2^13*(130459631616*j) by unfold Y w t Family8.t; omega,
      show 3204437372921+10567230160896*j=3204437372921+3^4*(130459631616*j) by omega]
  exact liftPath base _
theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨ba,aw⟩ := prices j
  have pa := ih _ aw (aBase j).1 (aBase j).2
  have pb := ih _ (Nat.lt_trans ba aw) (bBase j).1 (bBase j).2
  intro hx
  have ca := (converges_shift _ 24).mpr hx
  rw [(XW j).1,← (Xa j).1] at ca
  have cb := (converges_shift _ 9).mpr (pa ((converges_shift _ 2).mp ca))
  rw [(Ya j).1,← (Xb j).1] at cb
  have cy := (converges_shift _ 10).mpr (pb ((converges_shift _ 28).mp cb))
  rw [(Yb j).1,← (YW j).1] at cy
  exact (converges_shift _ 13).mp cy

theorem selector {x h p d e : Nat} (hr : h=10 ∨ h=11 ∨ h=12) (pr : p=1 ∨ p=3)
    (g : Historical x h p d e) (ih : LocalIH x) : Transfer (w x) := by
  rcases Base0SevenSelector.classify hr pr g with covered | ⟨_,rfl,rfl,phase⟩
  · exact Base0SevenSelector.transfer covered ih
  · obtain ⟨j,rfl⟩ := Base0SevenSelector.complement.mp ⟨d,e,g,phase⟩
    exact transfer j ih
end Base0Reserve13Complete

