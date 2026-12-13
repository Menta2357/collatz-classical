import CollatzResidualBase0Rank0Q12Lift1

namespace CollatzResidualBase0Rank0Phase63

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Variable620 (Path)
open Base0Lift1Direct (a1)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def a (j : Nat) := 63+162*j
def b (j : Nat) := 1813+4608*j
def c (j : Nat) := 4835+12288*j
def u (j : Nat) := 38685+98304*j
def cFirst (j : Nat) := 87051+221184*j
def cSecond (j : Nat) := 146899+373248*j
def uReentry (j : Nat) := 431901+884736*j
def uFirst (j : Nat) := 12285205+25165824*j
def uSecond (j : Nat) := 7774231+15925248*j
def uThird (j : Nat) := 147422467+301989888*j

def Removed (i : Nat) : Prop := ∃ j, i=a j

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
    ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i →
    ¬Base0K1L15Odds.Removed i → ¬Base0K1L15Even24.Removed i →
    ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed i →
    ¬Base0K1L15Even12.Removed i →
    ¬CollatzResidualBase0Rank0K1L15Exit147.Removed i →
    ¬Base0K1Q9.Removed i → ¬Base0Reserve15.Removed i →
    ¬Base0Corte58Q12.Removed58 i → ¬Base0Corte58Q12.RemovedQ12 i →
    ¬Base0Q12H5H4R0.Removed i → ¬Base0Q12H4RPos.Removed i →
    ¬Base0Q12H3_52.Removed i →
    (∀ p, i≠Base0Lift59Direct.a59 p) → (∀ n, i≠a1 n) → ¬Removed i → Transfer i

private theorem origin63_mod54 (n : Nat) : a n%54=9 := by
  unfold a
  omega

private theorem qOriginPhase (q : Nat) : Base0K1L15.a q%32=17 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

private theorem noCylinder45 {i : Nat} (phase : i%196608≠45) : ¬Excluded i := by
  intro hit
  rcases hit with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ <;>
    (unfold Base0Return45.originalA at eq; omega)

private theorem noNeighbor {i : Nat}
    (phase : i%128=21 ∨ i%128=29 ∨ i%128=11 ∨ i%128=83 ∨ i%128=23 ∨ i%128=3) :
    ¬Fusion701Pruned.NeighborGuard i := by
  rintro (⟨b,k,d,eq,book,_⟩ | ⟨b,k,d,eq,book,_⟩)
  · rcases phase with h|h|h|h|h|h <;> omega
  · have book32 : (81*b+25)%32=0 := by
      apply Nat.dvd_iff_mod_eq_zero.mp
      refine ⟨4^k*d,?_⟩
      calc
        81*b+25 = 32*4^k*d := book
        _ = 32*(4^k*d) := by ac_rfl
    rcases phase with h|h|h|h|h|h <;> omega

private theorem paySource (rem : Remaining0) (i : Nat)
    (ternaryPhase : i%3≠2) (outside54 : i%54≠9)
    (phase : i%128=21 ∨ i%128=29 ∨ i%128=11 ∨ i%128=83 ∨
      i%128=23 ∨ i%128=3) : Transfer i := by
  have odd : i%2=1 := by omega
  have reserve : ¬8192 ∣ i+1 := by rintro ⟨k,eq⟩; omega
  have no15 : i%32≠15 := by rcases phase with h|h|h|h|h|h <;> omega
  have no17 : i%32≠17 := by rcases phase with h|h|h|h|h|h <;> omega
  have no103 : i%128≠103 := by rcases phase with h|h|h|h|h|h <;> omega
  have no45 : i%196608≠45 := by rcases phase with h|h|h|h|h|h <;> omega
  have ternary : ¬3 ∣ i+1 := by
    rintro ⟨d,eq⟩
    omega
  have eligible : Eligible0 i := ⟨ternary,reserve,noNeighbor phase⟩
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  · apply rem i odd eligible no15 direct (noCylinder45 no45) no103
    · exact fun hit => no17 (Base0K1FirstCut.retired_phase hit)
    · exact fun hit => no17 (Base0K1Q0.removed_phase hit)
    · exact fun hit => no17 (Base0K1Q3.removed_phase hit)
    · exact fun hit => no17 (Base0K1Q6.removed_phase hit)
    · exact fun hit => no17 (Base0K1L15.direct17_phase hit)
    · exact fun hit => no17 (Base0K1L15.removed_phase hit)
    · exact fun hit => no17 (Base0K1L15Odds.removed_phase hit)
    · rintro ⟨q,_,_,_,_,_,rfl,_⟩
      exact no17 (qOriginPhase q)
    · rintro ⟨q,_,_,_,_,_,rfl,_⟩
      exact no17 (qOriginPhase q)
    · rintro ⟨q,_,_,_,_,_,rfl,_⟩
      exact no17 (qOriginPhase q)
    · rintro ⟨q,_,_,_,_,_,rfl,_⟩
      exact no17 (qOriginPhase q)
    · exact fun hit => no17 (Base0K1Q9.removedPhase hit)
    · exact fun hit => no17 (Base0Reserve15.removedPhase hit)
    · exact fun hit => no17 (Base0Corte58Q12.removed58Phase hit)
    · exact fun hit => no17 (Base0Corte58Q12.removedQ12Phase hit)
    · exact fun hit => no17 (Base0Q12H5H4R0.removedPhase hit)
    · exact fun hit => no17 (Base0Q12H4RPos.removedPhase hit)
    · exact fun hit => no17 (Base0Q12H3_52.removedPhase hit)
    · intro p eq
      unfold Base0Lift59Direct.a59 at eq
      simp only [Nat.reducePow] at eq
      omega
    · intro n eq
      unfold a1 at eq
      omega
    · rintro ⟨n,eq⟩
      exact outside54 (eq.symm ▸ origin63_mod54 n)

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

theorem aX (j : Nat) :
    Path (X (a j)) 1 (287+729*j) 1 1 "O" := by
  have book : Path 191 1 287 1 1 "O" := by unfold Path; decide +kernel
  rw [show X (a j)=191+486*j by unfold X a; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem bX (j : Nat) :
    Path (X (b j)) 9 (287+729*j) 3 37 "OEOEOEEEE" := by
  have book : Path 5441 9 287 3 37 "OEOEOEEEE" := by unfold Path; decide +kernel
  rw [show X (b j)=5441+13824*j by unfold X b; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem bY (j : Nat) :
    Path (Y (b j)) 8 (5165+13122*j) 3 23 "OOEOEEEE" := by
  have book : Path 48971 8 5165 3 23 "OOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (b j)=48971+124416*j by unfold Y b; omega]
  exact liftAffine (z:=486) book (by decide) (by decide) j

theorem cX (j : Nat) :
    Path (X (c j)) 11 (5165+13122*j) 6 2317 "OOEOEOEOEEO" := by
  have book : Path 14507 11 5165 6 2317 "OOEOEOEOEEO" := by unfold Path; decide +kernel
  rw [show X (c j)=14507+36864*j by unfold X c; omega]
  exact liftAffine (z:=18) book (by decide) (by decide) j

theorem cYZero (j : Nat) :
    Path (Y (c j)) 0 (130565+331776*j) 0 0 "" := by
  have book : Path 130565 0 130565 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (c j)=130565+331776*j by unfold Y c; omega]
  exact liftAffine (z:=331776) book (by decide) (by decide) j

theorem uX (j : Nat) :
    Path (X (u j)) 3 (130565+331776*j) 2 7 "OEO" := by
  have book : Path 116057 3 130565 2 7 "OEO" := by unfold Path; decide +kernel
  rw [show X (u j)=116057+294912*j by unfold X u; omega]
  exact liftAffine (z:=36864) book (by decide) (by decide) j

theorem uY (j : Nat) :
    Path (Y (u j)) 15 (2582+6561*j) 4 1261 "OOEEEEOEEEOEEEE" := by
  have book : Path 1044515 15 2582 4 1261 "OOEEEEOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (u j)=1044515+2654208*j by unfold Y u; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem aY (j : Nat) :
    Path (Y (a j)) 1 (2582+6561*j) 1 1 "O" := by
  have book : Path 1721 1 2582 1 1 "O" := by unfold Path; decide +kernel
  rw [show Y (a j)=1721+4374*j by unfold Y a; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem cX12 (j : Nat) :
    Path (X (c j)) 12 (7748+19683*j) 7 8999 "OOEOEOEOEEOO" := by
  have book : Path 14507 12 7748 7 8999 "OOEOEOEOEEOO" := by unfold Path; decide +kernel
  rw [show X (c j)=14507+36864*j by unfold X c; omega]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem cFirstX (j : Nat) :
    Path (X (cFirst j)) 13 (7748+19683*j) 5 10951 "OOEEEEOEEEEOO" := by
  have book : Path 261155 13 7748 5 10951 "OOEEEEOEEEEOO" := by unfold Path; decide +kernel
  rw [show X (cFirst j)=261155+663552*j by unfold X cFirst; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem cFirstY (j : Nat) :
    Path (Y (cFirst j)) 8 (743681+1889568*j) 4 179 "OEEOOOEE" := by
  have book : Path 2350397 8 743681 4 179 "OEEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (cFirst j)=2350397+5971968*j by unfold Y cFirst; omega]
  exact liftAffine (z:=23328) book (by decide) (by decide) j

theorem cSecondX (j : Nat) :
    Path (X (cSecond j)) 4 (743681+1889568*j) 3 23 "OOEO" := by
  have book : Path 440699 4 743681 3 23 "OOEO" := by unfold Path; decide +kernel
  rw [show X (cSecond j)=440699+1119744*j by unfold X cSecond; omega]
  exact liftAffine (z:=69984) book (by decide) (by decide) j

theorem cSecondY (j : Nat) :
    Path (Y (cSecond j)) 9 (23240+59049*j) 1 1 "OEEEEEEEE" := by
  have book : Path 3966293 9 23240 1 1 "OEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (cSecond j)=3966293+10077696*j by unfold Y cSecond; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem cY12 (j : Nat) :
    Path (Y (c j)) 12 (23240+59049*j) 6 9155 "OEEEOEOEOOEO" := by
  have book : Path 130565 12 23240 6 9155 "OEEEOEOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (c j)=130565+331776*j by unfold Y c; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem uReentryX (j : Nat) :
    Path (X (uReentry j)) 1 (1943558+3981312*j) 1 1 "O" := by
  have book : Path 1295705 1 1943558 1 1 "O" := by unfold Path; decide +kernel
  rw [show X (uReentry j)=1295705+2654208*j by unfold X uReentry; omega]
  exact liftAffine (z:=1327104) book (by decide) (by decide) j

theorem uFirstX (j : Nat) :
    Path (X (uFirst j)) 9 (1943558+3981312*j) 3 37 "OEOEOEEEE" := by
  have book : Path 36855617 9 1943558 3 37 "OEOEOEEEE" := by unfold Path; decide +kernel
  rw [show X (uFirst j)=36855617+75497472*j by unfold X uFirst; omega]
  exact liftAffine (z:=147456) book (by decide) (by decide) j

theorem uFirstY (j : Nat) :
    Path (Y (uFirst j)) 8 (34984043+71663616*j) 3 23 "OOEOEEEE" := by
  have book : Path 331700555 8 34984043 3 23 "OOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (uFirst j)=331700555+679477248*j by unfold Y uFirst; omega]
  exact liftAffine (z:=2654208) book (by decide) (by decide) j

theorem uSecondX (j : Nat) :
    Path (X (uSecond j)) 1 (34984043+71663616*j) 1 1 "O" := by
  have book : Path 23322695 1 34984043 1 1 "O" := by unfold Path; decide +kernel
  rw [show X (uSecond j)=23322695+47775744*j by unfold X uSecond; omega]
  exact liftAffine (z:=23887872) book (by decide) (by decide) j

theorem uSecondY (j : Nat) :
    Path (Y (uSecond j)) 0 (209904257+429981696*j) 0 0 "" := by
  have book : Path 209904257 0 209904257 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (uSecond j)=209904257+429981696*j by unfold Y uSecond; omega]
  exact liftAffine (z:=429981696) book (by decide) (by decide) j

theorem uThirdX (j : Nat) :
    Path (X (uThird j)) 9 (209904257+429981696*j) 5 655 "OOEOEEOEO" := by
  have book : Path 442267403 9 209904257 5 655 "OOEOEEOEO" := by unfold Path; decide +kernel
  rw [show X (uThird j)=442267403+905969664*j by unfold X uThird; omega]
  exact liftAffine (z:=1769472) book (by decide) (by decide) j

theorem uThirdY (j : Nat) :
    Path (Y (uThird j)) 12 (26238032+53747712*j) 3 89 "OEEEOOEEEEEE" := by
  have book : Path 3980406629 12 26238032 3 89 "OEEEOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (uThird j)=3980406629+8153726976*j by unfold Y uThird; omega]
  exact liftAffine (z:=1990656) book (by decide) (by decide) j

theorem uReentryY (j : Nat) :
    Path (Y (uReentry j)) 2 (26238032+53747712*j) 2 5 "OO" := by
  have book : Path 11661347 2 26238032 2 5 "OO" := by unfold Path; decide +kernel
  rw [show Y (uReentry j)=11661347+23887872*j by unfold Y uReentry; omega]
  exact liftAffine (z:=5971968) book (by decide) (by decide) j

private theorem pay_b (rem : Remaining0) (j : Nat) : Transfer (b j) :=
  paySource rem _ (by unfold b; omega) (by unfold b; omega)
    (by unfold b; omega)

private theorem pay_cFirst (rem : Remaining0) (j : Nat) : Transfer (cFirst j) :=
  paySource rem _ (by unfold cFirst; omega) (by unfold cFirst; omega)
    (by unfold cFirst; omega)

private theorem pay_cSecond (rem : Remaining0) (j : Nat) : Transfer (cSecond j) :=
  paySource rem _ (by unfold cSecond; omega) (by unfold cSecond; omega)
    (by unfold cSecond; omega)

private theorem pay_uFirst (rem : Remaining0) (j : Nat) : Transfer (uFirst j) :=
  paySource rem _ (by unfold uFirst; omega) (by unfold uFirst; omega)
    (by unfold uFirst; omega)

private theorem pay_uSecond (rem : Remaining0) (j : Nat) : Transfer (uSecond j) :=
  paySource rem _ (by unfold uSecond; omega) (by unfold uSecond; omega)
    (by unfold uSecond; omega)

private theorem pay_uThird (rem : Remaining0) (j : Nat) : Transfer (uThird j) :=
  paySource rem _ (by unfold uThird; omega) (by unfold uThird; omega)
    (by unfold uThird; omega)

theorem transferC (rem : Remaining0) (j : Nat) : Transfer (c j) := by
  intro hx
  have h1 := pay_cFirst rem j ((meeting (cX12 j) (cFirstX j)).mp hx)
  have h2 := pay_cSecond rem j ((meeting (cFirstY j) (cSecondX j)).mp h1)
  exact (meeting (cSecondY j) (cY12 j)).mp h2

theorem transferUReentry (rem : Remaining0) (j : Nat) : Transfer (uReentry j) := by
  intro hx
  have h1 := pay_uFirst rem j ((meeting (uReentryX j) (uFirstX j)).mp hx)
  have h2 := pay_uSecond rem j ((meeting (uFirstY j) (uSecondX j)).mp h1)
  have h3 := pay_uThird rem j ((meeting (uSecondY j) (uThirdX j)).mp h2)
  exact (meeting (uThirdY j) (uReentryY j)).mp h3

theorem reentry_iff (j : Nat) : u j%54=9 ↔ j%9=4 := by
  unfold u
  omega

theorem transferU (rem : Remaining0) (j : Nat) : Transfer (u j) := by
  by_cases reentry : j%9=4
  · have eq : u j = uReentry (j/9) := by unfold u uReentry; omega
    rw [eq]
    exact transferUReentry rem (j/9)
  · exact paySource rem _ (by unfold u; omega) (fun h => reentry ((reentry_iff j).mp h))
      (by unfold u; omega)

theorem transferFamily (rem : Remaining0) (j : Nat) : Transfer (a j) := by
  intro hx
  have hb := pay_b rem j ((meeting (aX j) (bX j)).mp hx)
  have hc := transferC rem j ((meeting (bY j) (cX j)).mp hb)
  have hu := transferU rem j ((meeting (cYZero j) (uX j)).mp hc)
  exact (meeting (uY j) (aY j)).mp hu

theorem fresh63 : Removed 63 := ⟨0,rfl⟩

theorem support_iff (i : Nat) : Removed i ↔ i%2=1 ∧ i%81=63 := by
  constructor
  · rintro ⟨j,rfl⟩
    unfold a
    omega
  · rintro ⟨odd,phase⟩
    refine ⟨i/162,?_⟩
    unfold a
    omega

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0Q12Lift1.Remaining0 := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 no59 no1
  by_cases hit : Removed i
  · rcases hit with ⟨j,rfl⟩
    exact transferFamily rem j
  · exact rem i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 no59 no1 hit

theorem remaining_iff : CollatzResidualBase0Rank0Q12Lift1.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 no59 no1 _ =>
    old i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 no59 no1,
    restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0Q12Lift1.convergence_iff_remaining.trans remaining_iff

end CollatzResidualBase0Rank0Phase63
