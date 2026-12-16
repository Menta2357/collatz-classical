import Base0Q12H3EvenRank2S3

namespace Base0Q12H3EvenRank2S4

open CollatzCharacterBridge.CoberturaInverted TerrasClock
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Variable620 (Path)
open Base0Q12H3Even (CleanOdd)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem transport {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v)
    (hx : Converges x) : Converges y :=
  (pathConv right).mpr ((pathConv left).mp hx)

theorem r1450_1536L0 (j : Nat) :
    Path (X (1450+1536*j)) 9 (26+27*j) 1 256
      "EEEEEEEEO" := by
  have book : Path 4352 9 26 1 256
      "EEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (1450+1536*j)=4352+4608*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1450_1536R0 (j : Nat) :
    Path (X (90+96*j)) 5 (26+27*j) 1 16
      "EEEEO" := by
  have book : Path 272 5 26 1 16
      "EEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (90+96*j)=272+288*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1450_1536L1 (j : Nat) :
    Path (Y (90+96*j)) 5 (2069+2187*j) 3 58
      "EOEOO" := by
  have book : Path 2450 5 2069 3 58
      "EOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (90+96*j)=2450+2592*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1450_1536R1 (j : Nat) :
    Path (X (13066+13824*j)) 9 (2069+2187*j) 3 928
      "EEEEEOEOO" := by
  have book : Path 39200 9 2069 3 928
      "EEEEEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (13066+13824*j)=39200+41472*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1450_1536L2 (j : Nat) :
    Path (Y (13066+13824*j)) 9 (18605+19683*j) 3 106
      "EOEOEEOEE" := by
  have book : Path 352802 9 18605 3 106
      "EOEOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (13066+13824*j)=352802+373248*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1450_1536R2 (j : Nat) :
    Path (X (11613+12288*j)) 12 (18605+19683*j) 7 8813
      "OEOOEEOOEOEO" := by
  have book : Path 34841 12 18605 7 8813
      "OEOOEEOOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (11613+12288*j)=34841+36864*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1450_1536L3 (j : Nat) :
    Path (Y (11613+12288*j)) 12 (689+729*j) 2 5
      "OOEEEEEEEEEE" := by
  have book : Path 313571 12 689 2 5
      "OOEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (11613+12288*j)=313571+331776*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1450_1536R3 (j : Nat) :
    Path (X (1632+1728*j)) 6 (689+729*j) 2 14
      "EOEOEE" := by
  have book : Path 4898 6 689 2 14
      "EOEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (1632+1728*j)=4898+5184*j by
    unfold X; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1450_1536L4 (j : Nat) :
    Path (Y (1632+1728*j)) 6 (6200+6561*j) 2 44
      "EEOEEO" := by
  have book : Path 44084 6 6200 2 44
      "EEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (1632+1728*j)=44084+46656*j by
    unfold Y; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r1450_1536R4 (j : Nat) :
    Path (X (2901+3072*j)) 10 (6200+6561*j) 6 2855
      "OEOEOEOEOO" := by
  have book : Path 8705 10 6200 6 2855
      "OEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (2901+3072*j)=8705+9216*j by
    unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem r1450_1536L5 (j : Nat) :
    Path (Y (2901+3072*j)) 10 (18593+19683*j) 5 911
      "OOEOEEOEEO" := by
  have book : Path 78347 10 18593 5 911
      "OOEOEEOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (2901+3072*j)=78347+82944*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r1450_1536R5 (j : Nat) :
    Path (Y (1450+1536*j)) 9 (18593+19683*j) 5 1306
      "EOEOEOEOO" := by
  have book : Path 39170 9 18593 5 1306
      "EOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (1450+1536*j)=39170+41472*j by
    unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem transfer1450_1536 (clean : CleanOdd) (j : Nat) :
    Transfer (1450+1536*j) := by
  have p0 : Transfer (90+96*j) := by
    by_cases hr0 : j%12=0
    ·
      have eq : 90+96*j=90+1152*(0+1*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer90_1152 clean (0+1*(j/12))
    by_cases hr1 : j%12=1
    ·
      have eq : 90+96*j=186+1152*(0+1*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer186_1152 clean (0+1*(j/12))
    by_cases hr2 : j%12=2
    ·
      have eq : 90+96*j=282+1152*(0+1*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer282_1152 clean (0+1*(j/12))
    by_cases hr3 : j%12=3
    ·
      have eq : 90+96*j=378+1152*(0+1*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S2.transfer378_1152 clean (0+1*(j/12))
    by_cases hr4 : j%12=4
    ·
      have eq : 90+96*j=474+1152*(0+1*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer474_1152 clean (0+1*(j/12))
    by_cases hr5 : j%12=5
    ·
      have eq : 90+96*j=570+1152*(0+1*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer570_1152 clean (0+1*(j/12))
    by_cases hr6 : j%12=6
    ·
      have eq : 90+96*j=666+1152*(0+1*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer666_1152 clean (0+1*(j/12))
    by_cases hr7 : j%12=7
    ·
      have eq : 90+96*j=762+1152*(0+1*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S2.transfer762_1152 clean (0+1*(j/12))
    by_cases hr8 : j%12=8
    ·
      have eq : 90+96*j=858+1152*(0+1*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer858_1152 clean (0+1*(j/12))
    by_cases hr9 : j%12=9
    ·
      have eq : 90+96*j=954+1152*(0+1*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer954_1152 clean (0+1*(j/12))
    by_cases hr10 : j%12=10
    ·
      have eq : 90+96*j=1050+1152*(0+1*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S1.transfer1050_1152 clean (0+1*(j/12))
    by_cases hr11 : j%12=11
    ·
      have eq : 90+96*j=1146+1152*(0+1*(j/12)) := by omega
      rw [eq]
      exact Base0Q12H3EvenRank2S2.transfer1146_1152 clean (0+1*(j/12))
    · have bound : j%12<12 := Nat.mod_lt _ (by decide)
      omega
  have p1 : Transfer (13066+13824*j) := by
    have eq : 13066+13824*j=10+768*(17+18*j) := by omega
    rw [eq]
    exact Base0Q12H3EvenRank2S3.transfer10_768 clean (17+18*j)
  have p2 : Transfer (11613+12288*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  have p3 : Transfer (1632+1728*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p4 : Transfer (2901+3072*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have h0 := p0 (transport (r1450_1536L0 j) (r1450_1536R0 j) hx)
  have h1 := p1 (transport (r1450_1536L1 j) (r1450_1536R1 j) h0)
  have h2 := p2 (transport (r1450_1536L2 j) (r1450_1536R2 j) h1)
  have h3 := p3 (transport (r1450_1536L3 j) (r1450_1536R3 j) h2)
  have h4 := p4 (transport (r1450_1536L4 j) (r1450_1536R4 j) h3)
  exact transport (r1450_1536L5 j) (r1450_1536R5 j) h4

end Base0Q12H3EvenRank2S4
