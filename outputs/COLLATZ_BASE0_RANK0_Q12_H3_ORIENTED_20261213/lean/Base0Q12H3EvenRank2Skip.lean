import Base0Q12H3EvenRank2S8

namespace Base0Q12H3EvenRank2Skip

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

theorem firstCut (j : Nat) :
    Path (X (2730+24576*j)) 6 (128+1152*j) 0 0 "EEEEEE" := by
  have book : Path 8192 6 128 0 0 "EEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (2730+24576*j)=8192+73728*j by unfold X; omega]
  exact liftAffine (z:=1152) book (by decide) (by decide) j

theorem rL0 (j : Nat) :
    Path (Y (42+384*j)) 7 (244+2187*j) 3 74 "EOEOEOE" := by
  have book : Path 1154 7 244 3 74 "EOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (42+384*j)=1154+10368*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem rR0 (j : Nat) :
    Path (X (288+2592*j)) 5 (244+2187*j) 2 14 "EOEOE" := by
  have book : Path 866 5 244 2 14 "EOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (288+2592*j)=866+7776*j by unfold X; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem rL1 (j : Nat) :
    Path (Y (288+2592*j)) 5 (731+6561*j) 1 4 "EEOEE" := by
  have book : Path 7796 5 731 1 4 "EEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (288+2592*j)=7796+69984*j by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem rR1 (j : Nat) :
    Path (X (5464+49152*j)) 14 (731+6561*j) 6 25478 "EOEEEOEOEOEOEO" := by
  have book : Path 16394 14 731 6 25478 "EOEEEOEOEOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (5464+49152*j)=16394+147456*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem rL2 (j : Nat) :
    Path (Y (5464+49152*j)) 14 (2189+19683*j) 5 10412 "EEOOOEEEEOEEEO" := by
  have book : Path 147548 14 2189 5 10412 "EEOOOEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (5464+49152*j)=147548+1327104*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem rR2 (j : Nat) :
    Path (X (1728+15552*j)) 6 (2189+19683*j) 3 74 "EOEOEO" := by
  have book : Path 5186 6 2189 3 74 "EOEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (1728+15552*j)=5186+46656*j by unfold X; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem rL3 (j : Nat) :
    Path (Y (1728+15552*j)) 6 (2188+19683*j) 1 4 "EEOEEE" := by
  have book : Path 46676 6 2188 1 4 "EEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (1728+15552*j)=46676+419904*j by unfold Y; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem rR3 (j : Nat) :
    Path (X (10923+98304*j)) 15 (2188+19683*j) 7 26207 "OOEEEOEOEOEOEOE" := by
  have book : Path 32771 15 2188 7 26207 "OOEEEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show X (10923+98304*j)=32771+294912*j by unfold X; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem rL4 (j : Nat) :
    Path (Y (10923+98304*j)) 15 (6562+59049*j) 6 11627 "OEEOOEOEEOEEEOE" := by
  have book : Path 294941 15 6562 6 11627 "OEEOOEOEEOEEEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (10923+98304*j)=294941+2654208*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem rR4 (j : Nat) :
    Path (Y (2730+24576*j)) 13 (6562+59049*j) 6 6734 "EOEOEOEOEOEOE" := by
  have book : Path 73730 13 6562 6 6734 "EOEOEOEOEOEOE" := by
    unfold Path
    decide +kernel
  rw [show Y (2730+24576*j)=73730+663552*j by unfold Y; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem price (j : Nat) : 42+384*j < 2730+24576*j := by omega

theorem skipWith (clean : CleanOdd) (j : Nat)
    (payB : Transfer (42+384*j)) : Transfer (2730+24576*j) := by
  have p0 : Transfer (288+2592*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p1 : Transfer (5464+49152*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p2 : Transfer (1728+15552*j) :=
    Base0Q12H3EvenRank1Complete.transferMult4 clean _ (by omega) (by omega)
  have p3 : Transfer (10923+98304*j) := clean _ (by omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by intro dvd; have modEq := Nat.dvd_iff_mod_eq_zero.mp dvd; omega)
    (by omega) (by omega)
    (by intro q eq; unfold Base0Corte58Q12.aQ at eq; omega)
  intro hx
  have hbX : Converges (X (42+384*j)) := by
    have reached := (pathConv (firstCut j)).mp hx
    have eq : X (42+384*j)=128+1152*j := by unfold X; omega
    rwa [eq]
  have hB := payB hbX
  have h0 := p0 (transport (rL0 j) (rR0 j) hB)
  have h1 := p1 (transport (rL1 j) (rR1 j) h0)
  have h2 := p2 (transport (rL2 j) (rR2 j) h1)
  have h3 := p3 (transport (rL3 j) (rR3 j) h2)
  exact transport (rL4 j) (rR4 j) h3

end Base0Q12H3EvenRank2Skip
