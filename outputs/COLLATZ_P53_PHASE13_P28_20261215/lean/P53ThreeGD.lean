import P53ThreeCoverage
import P53ThreeG
import P53ThreeD

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals

set_option maxHeartbeats 3000000

def g (n : Nat) := 1365+2048*n
def d (n : Nat) := 771+1179648*n

theorem transferG (n : Nat) (ih : IH (g n)) : Transfer (g n) := by
  rcases coverG n with h0 | h1 | h2
  · have eq : g n=3413+4096*(n/2) := by
      unfold g
      omega
    rw [eq] at ih ⊢
    exact G00Transfer (n/2) ih
  · have eq : g n=1365+8192*(n/4) := by
      unfold g
      omega
    rw [eq] at ih ⊢
    exact G01Transfer (n/4) ih
  · have eq : g n=5461+8192*(n/4) := by
      unfold g
      omega
    rw [eq] at ih ⊢
    exact G02Transfer (n/4) ih

theorem transferD (n : Nat) (ih : IH (d n)) : Transfer (d n) := by
  rcases coverD n with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · have eq : d n=2360067+4718592*(n/4) := by
      unfold d
      omega
    rw [eq] at ih ⊢
    exact D00Transfer (n/4) ih
  · have eq : d n=771+9437184*(n/8) := by
      unfold d
      omega
    rw [eq] at ih ⊢
    exact D01Transfer (n/8) ih
  · have eq : d n=4719363+9437184*(n/8) := by
      unfold d
      omega
    rw [eq] at ih ⊢
    exact D02Transfer (n/8) ih
  · have eq : d n=3539715+9437184*(n/8) := by
      unfold d
      omega
    rw [eq] at ih ⊢
    exact D03Transfer (n/8) ih
  · have eq : d n=8258307+9437184*(n/8) := by
      unfold d
      omega
    rw [eq] at ih ⊢
    exact D04Transfer (n/8) ih
  · have eq : d n=5899011+18874368*(n/16) := by
      unfold d
      omega
    rw [eq] at ih ⊢
    exact D05Transfer (n/16) ih
  · have eq : d n=15336195+18874368*(n/16) := by
      unfold d
      omega
    rw [eq] at ih ⊢
    exact D06Transfer (n/16) ih
  · have eq : d n=1180419+37748736*(n/32) := by
      unfold d
      omega
    rw [eq] at ih ⊢
    exact D07Transfer (n/32) ih
  · have eq : d n=10617603+37748736*(n/32) := by
      unfold d
      omega
    rw [eq] at ih ⊢
    exact D08Transfer (n/32) ih
  · have eq : d n=29491971+37748736*(n/32) := by
      unfold d
      omega
    rw [eq] at ih ⊢
    exact D09Transfer (n/32) ih
  · have eq : d n=20054787+75497472*(n/64) := by
      unfold d
      omega
    rw [eq] at ih ⊢
    exact D10Transfer (n/64) ih
  · have eq : d n=57803523+75497472*(n/64) := by
      unfold d
      omega
    rw [eq] at ih ⊢
    exact D11Transfer (n/64) ih

end P53Three
