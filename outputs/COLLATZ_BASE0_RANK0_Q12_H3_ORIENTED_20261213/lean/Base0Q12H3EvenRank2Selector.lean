import Base0Q12H3EvenRank2Skip

namespace Base0Q12H3EvenRank2Selector

open CollatzCharacterBridge.CoberturaInverted
open Base0Q12H3Even (CleanOdd)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem transferRank2 (clean : CleanOdd) :
    ∀ i : Nat, i%8=2 → i%3=0 → Transfer i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro r8 phase
    by_cases hp18 : i%96=18
    · let j := i/96
      by_cases hs0 : j%4=0
      ·
        have eq : i=18+384*(j/4) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S5.transfer18_384 clean (j/4)
      by_cases hs1 : j%4=1
      ·
        have eq : i=114+384*(j/4) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S5.transfer114_384 clean (j/4)
      by_cases hs2 : j%4=2
      ·
        have eq : i=210+384*(j/4) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S5.transfer210_384 clean (j/4)
      by_cases hs3 : j%4=3
      ·
        have eq : i=306+384*(j/4) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S5.transfer306_384 clean (j/4)
      · have bound : j%4<4 := Nat.mod_lt _ (by decide)
        omega
    by_cases hp42 : i%96=42
    · let j := i/96
      by_cases hj1 : j%4=1
      ·
        have eq : i=138+384*(j/4) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S3.transfer138_384 clean (j/4)
      by_cases hj2 : j%4=2
      ·
        have eq : i=234+384*(j/4) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S3.transfer234_384 clean (j/4)
      by_cases hj3 : j%4=3
      ·
        have eq : i=330+384*(j/4) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S3.transfer330_384 clean (j/4)
      have hj0 : j%4=0 := by omega
      let k := j/4
      by_cases hk0 : k%4=0
      ·
        have eq : i=42+1536*(k/4) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S6.transfer42_1536 clean (k/4)
      by_cases hk1 : k%4=1
      ·
        by_cases h1 : k%12=1
        ·
          have eq : i=426+4608*(k/12) := by omega
          rw [eq]
          exact Base0Q12H3EvenRank2S6.transfer426_4608 clean (k/12)
        by_cases h5 : k%12=5
        ·
          have eq : i=1962+4608*(k/12) := by omega
          rw [eq]
          exact Base0Q12H3EvenRank2S6.transfer1962_4608 clean (k/12)
        by_cases h9 : k%12=9
        ·
          have eq : i=3498+4608*(k/12) := by omega
          rw [eq]
          exact Base0Q12H3EvenRank2S6.transfer3498_4608 clean (k/12)
        · omega
      by_cases hk2 : k%4=2
      ·
        by_cases h2 : k%12=2
        ·
          have eq : i=810+4608*(k/12) := by omega
          rw [eq]
          exact Base0Q12H3EvenRank2S6.transfer810_4608 clean (k/12)
        by_cases h6 : k%12=6
        ·
          have eq : i=2346+4608*(k/12) := by omega
          rw [eq]
          exact Base0Q12H3EvenRank2S6.transfer2346_4608 clean (k/12)
        by_cases h10 : k%12=10
        ·
          have eq : i=3882+4608*(k/12) := by omega
          rw [eq]
          exact Base0Q12H3EvenRank2S6.transfer3882_4608 clean (k/12)
        · omega
      have hk3 : k%4=3 := by omega
      by_cases hk8 : k%8=3
      ·
        have eq : i=1194+3072*(k/8) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S7.transfer1194_3072 clean (k/8)
      have hk7 : k%8=7 := by omega
      by_cases hk15 : k%16=15
      ·
        have eq : i=5802+6144*(k/16) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S7.transfer5802_6144 clean (k/16)
      have hk16 : k%16=7 := by omega
      let n := k/16
      by_cases hn1 : n%4=1
      ·
        have eq : i=8874+24576*(n/4) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S8.transfer8874_24576 clean (n/4)
      by_cases hn2 : n%4=2
      ·
        have eq : i=15018+24576*(n/4) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S8.transfer15018_24576 clean (n/4)
      by_cases hn3 : n%4=3
      ·
        have eq : i=21162+24576*(n/4) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S8.transfer21162_24576 clean (n/4)
      have hn0 : n%4=0 := by omega
      let u := n/4
      have eq : i=2730+24576*u := by dsimp [u,n,k,j] at *; omega
      have smaller : 42+384*u<i := by rw [eq]; exact Base0Q12H3EvenRank2Skip.price u
      have payB : Transfer (42+384*u) := ih _ smaller (by omega) (by omega)
      rw [eq]
      exact Base0Q12H3EvenRank2Skip.skipWith clean u payB
    by_cases hp66 : i%96=66
    ·
      have eq : i=66+96*(i/96) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S0.transfer66_96 clean (i/96)
    by_cases hp90 : i%96=90
    · let j := i/96
      by_cases hs0 : j%12=0
      ·
        have eq : i=90+1152*(j/12) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S1.transfer90_1152 clean (j/12)
      by_cases hs1 : j%12=1
      ·
        have eq : i=186+1152*(j/12) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S1.transfer186_1152 clean (j/12)
      by_cases hs2 : j%12=2
      ·
        have eq : i=282+1152*(j/12) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S1.transfer282_1152 clean (j/12)
      by_cases hs3 : j%12=3
      ·
        have eq : i=378+1152*(j/12) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S2.transfer378_1152 clean (j/12)
      by_cases hs4 : j%12=4
      ·
        have eq : i=474+1152*(j/12) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S1.transfer474_1152 clean (j/12)
      by_cases hs5 : j%12=5
      ·
        have eq : i=570+1152*(j/12) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S1.transfer570_1152 clean (j/12)
      by_cases hs6 : j%12=6
      ·
        have eq : i=666+1152*(j/12) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S1.transfer666_1152 clean (j/12)
      by_cases hs7 : j%12=7
      ·
        have eq : i=762+1152*(j/12) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S2.transfer762_1152 clean (j/12)
      by_cases hs8 : j%12=8
      ·
        have eq : i=858+1152*(j/12) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S1.transfer858_1152 clean (j/12)
      by_cases hs9 : j%12=9
      ·
        have eq : i=954+1152*(j/12) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S1.transfer954_1152 clean (j/12)
      by_cases hs10 : j%12=10
      ·
        have eq : i=1050+1152*(j/12) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S1.transfer1050_1152 clean (j/12)
      by_cases hs11 : j%12=11
      ·
        have eq : i=1146+1152*(j/12) := by omega
        rw [eq]
        exact Base0Q12H3EvenRank2S2.transfer1146_1152 clean (j/12)
      · have bound : j%12<12 := Nat.mod_lt _ (by decide)
        omega
    · omega

end Base0Q12H3EvenRank2Selector
