import P53ThreeSafeStock

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open CollatzResidualBase0Rank0A1563P28Q37 (Old Added)
open A1563Clock (Live)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem uOfSafe {i : Nat} (h : Safe i)
    (nd : ¬Base0Direct27.Direct i)
    (nf : ¬CollatzResidualBase0Rank0A11Favorable.Removed i) : U i := by
  have stock := stockOfSafe h nd nf
  rcases h with ⟨_,n2,n3,n2047,n93,n15,n1585,n45,n103,n54,n205,n343,
    n443,n797,n1387,n1431,n1563,n1917,n683,n1365,nD⟩
  have noBlock : ¬P53Block1365.Block i := by
    intro hit
    have mod2048 : i%2048=1365 := by
      calc
        i%2048=(i%1048576)%2048 := (Nat.mod_mod_of_dvd i (by decide)).symm
        _=1365 := by rw [hit]
    exact n1365 mod2048
  refine ⟨⟨stock,noBlock⟩,?_⟩
  rintro (ha|hg|hd)
  · exact n683 ha
  · exact n1365 hg
  · exact nD hd

theorem pay {i j : Nat} (ih : IH i) (h : Safe j) (down : Down i j) :
    Transfer j := by
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer j direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  exact ih j (uOfSafe h direct fav) down

end P53Three
