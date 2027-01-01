import CollatzResidualBase0Rank0Phase63

namespace CollatzResidualBase0Rank0Phase117

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Variable620 (Path)
open Base0Lift1Direct (a1)
open Base0Lift59Direct (a59)
open CollatzResidualBase0Rank0Q12Lift1 (outside_support_iff)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def a (j : Nat) := 117+162*j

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
    (∀ p, i≠Base0Lift59Direct.a59 p) → (∀ n, i≠a1 n) → ¬CollatzResidualBase0Rank0Phase63.Removed i → ¬Removed i → Transfer i

private theorem origin117_mod54 (j : Nat) : a j%54=9 := by
  unfold a
  omega

private theorem origin63_mod54 (j : Nat) : CollatzResidualBase0Rank0Phase63.a j%54=9 := by
  unfold CollatzResidualBase0Rank0Phase63.a
  omega

private theorem origin59_mod54 (j : Nat) : Base0Lift59Direct.a59 j%54=9 := by
  unfold Base0Lift59Direct.a59
  simp only [Nat.reducePow]
  omega

private theorem origin1_mod54 (j : Nat) : a1 j%54=9 := by
  unfold a1
  omega

private theorem qOriginPhase (q : Nat) : Base0K1L15.a q%32=17 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

private theorem noCylinder45 {i : Nat} (phase : i%196608≠45) : ¬Excluded i := by
  intro hit
  rcases hit with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ <;>
    (unfold Base0Return45.originalA at eq; omega)

private theorem noNeighbor {i : Nat} (odd : i%2=1) (no93 : i%128≠93) :
    ¬Fusion701Pruned.NeighborGuard i := by
  rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,k,d,eq,book,_⟩)
  · omega
  · have multiple : 81*b+25=32*(4^k*d) := by simpa [Nat.mul_assoc] using book
    have inverse : b+1376*b+425=32*(17*(4^k*d)) := by omega
    exact no93 (by omega)

private theorem paySource (rem : Remaining0) (i : Nat)
    (odd : i%2=1) (ternaryPhase : i%3≠2) (outside54 : i%54≠9)
    (no8191 : i%8192≠8191) (no15 : i%32≠15) (no17 : i%32≠17)
    (no13 : i%32≠13) (no103 : i%128≠103) (no93 : i%128≠93) : Transfer i := by
  have no45 : i%196608≠45 := by omega
  have reserve : ¬8192 ∣ i+1 := by rintro ⟨k,eq⟩; omega
  have ternary : ¬3 ∣ i+1 := by rintro ⟨k,eq⟩; omega
  have eligible : Eligible0 i := ⟨ternary,reserve,noNeighbor odd no93⟩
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
      exact outside54 (eq.symm ▸ origin59_mod54 p)
    · intro n eq
      exact outside54 (eq.symm ▸ origin1_mod54 n)
    · rintro ⟨n,eq⟩
      exact outside54 (eq.symm ▸ origin63_mod54 n)
    · rintro ⟨n,eq⟩
      exact outside54 (eq.symm ▸ origin117_mod54 n)

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

def a0 (j : Nat) := 117+324*j
def u0_1 (j : Nat) := 3349+9216*j
def u0_2 (j : Nat) := 30147+82944*j
def u0_3 (j : Nat) := 2170645+5971968*j
def u0_4 (j : Nat) := 406995+1119744*j
def u0_5 (j : Nat) := 40195+110592*j

theorem r0_0L (j : Nat) :
    Path (X (a0 j)) 1 (530+1458*j) 1 1 "O" := by
  have book : Path 353 1 530 1 1 "O" := by unfold Path; decide +kernel
  rw [show X (a0 j)=353+972*j by unfold X a0; omega]
  exact liftAffine (z:=486) book (by decide) (by decide) j

theorem r0_0R (j : Nat) :
    Path (X (u0_1 j)) 9 (530+1458*j) 3 37 "OEOEOEEEE" := by
  have book : Path 10049 9 530 3 37 "OEOEOEEEE" := by unfold Path; decide +kernel
  rw [show X (u0_1 j)=10049+27648*j by unfold X u0_1; omega]
  exact liftAffine (z:=54) book (by decide) (by decide) j

theorem r0_1L (j : Nat) :
    Path (Y (u0_1 j)) 0 (90443+248832*j) 0 0 "" := by
  have book : Path 90443 0 90443 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (u0_1 j)=90443+248832*j by unfold Y u0_1; omega]
  exact liftAffine (z:=248832) book (by decide) (by decide) j

theorem r0_1R (j : Nat) :
    Path (X (u0_2 j)) 0 (90443+248832*j) 0 0 "" := by
  have book : Path 90443 0 90443 0 0 "" := by unfold Path; decide +kernel
  rw [show X (u0_2 j)=90443+248832*j by unfold X u0_2; omega]
  exact liftAffine (z:=248832) book (by decide) (by decide) j

theorem r0_2L (j : Nat) :
    Path (Y (u0_2 j)) 6 (343403+944784*j) 3 89 "OEEEOO" := by
  have book : Path 813989 6 343403 3 89 "OEEEOO" := by unfold Path; decide +kernel
  rw [show Y (u0_2 j)=813989+2239488*j by unfold Y u0_2; omega]
  exact liftAffine (z:=34992) book (by decide) (by decide) j

theorem r0_2R (j : Nat) :
    Path (X (u0_3 j)) 9 (343403+944784*j) 3 37 "OEOEOEEEE" := by
  have book : Path 6511937 9 343403 3 37 "OEOEOEEEE" := by unfold Path; decide +kernel
  rw [show X (u0_3 j)=6511937+17915904*j by unfold X u0_3; omega]
  exact liftAffine (z:=34992) book (by decide) (by decide) j

theorem r0_3L (j : Nat) :
    Path (Y (u0_3 j)) 11 (2317970+6377292*j) 4 325 "OOEOEEEEOEE" := by
  have book : Path 58607435 11 2317970 4 325 "OOEOEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (u0_3 j)=58607435+161243136*j by unfold Y u0_3; omega]
  exact liftAffine (z:=78732) book (by decide) (by decide) j

theorem r0_3R (j : Nat) :
    Path (X (u0_4 j)) 7 (2317970+6377292*j) 5 319 "OOEOOEO" := by
  have book : Path 1220987 7 2317970 5 319 "OOEOOEO" := by unfold Path; decide +kernel
  rw [show X (u0_4 j)=1220987+3359232*j by unfold X u0_4; omega]
  exact liftAffine (z:=26244) book (by decide) (by decide) j

theorem r0_4L (j : Nat) :
    Path (Y (u0_4 j)) 9 (64388+177147*j) 1 1 "OEEEEEEEE" := by
  have book : Path 10988885 9 64388 1 1 "OEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (u0_4 j)=10988885+30233088*j by unfold Y u0_4; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) j

theorem r0_4R (j : Nat) :
    Path (X (u0_5 j)) 12 (64388+177147*j) 7 9479 "OOEOEEOEOOEO" := by
  have book : Path 120587 12 64388 7 9479 "OOEOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (u0_5 j)=120587+331776*j by unfold X u0_5; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r0_5L (j : Nat) :
    Path (Y (u0_5 j)) 12 (7154+19683*j) 3 89 "OEEEOOEEEEEE" := by
  have book : Path 1085285 12 7154 3 89 "OEEEOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (u0_5 j)=1085285+2985984*j by unfold Y u0_5; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem r0_5R (j : Nat) :
    Path (Y (a0 j)) 2 (7154+19683*j) 2 5 "OO" := by
  have book : Path 3179 2 7154 2 5 "OO" := by unfold Path; decide +kernel
  rw [show Y (a0 j)=3179+8748*j by unfold Y a0; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem transfer0 (rem : Remaining0) (j : Nat) : Transfer (a (0+2*j)) := by
  rw [show a (0+2*j)=a0 j by unfold a a0; omega]
  intro hx
  have p1 : Transfer (u0_1 j) := by
    apply paySource rem <;> unfold u0_1 <;> omega
  have h1 := p1 ((meeting (r0_0L j) (r0_0R j)).mp hx)
  have p2 : Transfer (u0_2 j) := by
    apply paySource rem <;> unfold u0_2 <;> omega
  have h2 := p2 ((meeting (r0_1L j) (r0_1R j)).mp h1)
  have p3 : Transfer (u0_3 j) := by
    apply paySource rem <;> unfold u0_3 <;> omega
  have h3 := p3 ((meeting (r0_2L j) (r0_2R j)).mp h2)
  have p4 : Transfer (u0_4 j) := by
    apply paySource rem <;> unfold u0_4 <;> omega
  have h4 := p4 ((meeting (r0_3L j) (r0_3R j)).mp h3)
  have p5 : Transfer (u0_5 j) := by
    apply paySource rem <;> unfold u0_5 <;> omega
  have h5 := p5 ((meeting (r0_4L j) (r0_4R j)).mp h4)
  exact (meeting (r0_5L j) (r0_5R j)).mp h5

def rowA1 (j : Nat) := 279+648*j
def u1_1 (j : Nat) := 7957+18432*j

theorem r1_0L (j : Nat) :
    Path (X (rowA1 j)) 1 (1259+2916*j) 1 1 "O" := by
  have book : Path 839 1 1259 1 1 "O" := by unfold Path; decide +kernel
  rw [show X (rowA1 j)=839+1944*j by unfold X rowA1; omega]
  exact liftAffine (z:=972) book (by decide) (by decide) j

theorem r1_0R (j : Nat) :
    Path (X (u1_1 j)) 9 (1259+2916*j) 3 37 "OEOEOEEEE" := by
  have book : Path 23873 9 1259 3 37 "OEOEOEEEE" := by unfold Path; decide +kernel
  rw [show X (u1_1 j)=23873+55296*j by unfold X u1_1; omega]
  exact liftAffine (z:=108) book (by decide) (by decide) j

theorem r1_1L (j : Nat) :
    Path (Y (u1_1 j)) 11 (8498+19683*j) 4 325 "OOEOEEEEOEE" := by
  have book : Path 214859 11 8498 4 325 "OOEOEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (u1_1 j)=214859+497664*j by unfold Y u1_1; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r1_1R (j : Nat) :
    Path (Y (rowA1 j)) 3 (8498+19683*j) 2 7 "OEO" := by
  have book : Path 7553 3 8498 2 7 "OEO" := by unfold Path; decide +kernel
  rw [show Y (rowA1 j)=7553+17496*j by unfold Y rowA1; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem transfer1 (rem : Remaining0) (j : Nat) : Transfer (a (1+4*j)) := by
  rw [show a (1+4*j)=rowA1 j by unfold a rowA1; omega]
  intro hx
  have p1 : Transfer (u1_1 j) := by
    apply paySource rem <;> unfold u1_1 <;> omega
  have h1 := p1 ((meeting (r1_0L j) (r1_0R j)).mp hx)
  exact (meeting (r1_1L j) (r1_1R j)).mp h1

def a3 (j : Nat) := 603+5184*j
def u3_1 (j : Nat) := 25771+221184*j
def u3_2 (j : Nat) := 51541+442368*j
def u3_3 (j : Nat) := 11449+98304*j

theorem r3_0L (j : Nat) :
    Path (X (a3 j)) 5 (1529+13122*j) 3 31 "OOEEO" := by
  have book : Path 1811 5 1529 3 31 "OOEEO" := by unfold Path; decide +kernel
  rw [show X (a3 j)=1811+15552*j by unfold X a3; omega]
  exact liftAffine (z:=486) book (by decide) (by decide) j

theorem r3_0R (j : Nat) :
    Path (X (u3_1 j)) 12 (1529+13122*j) 4 269 "OOEEEOEOEEEE" := by
  have book : Path 77315 12 1529 4 269 "OOEEEOEOEEEE" := by unfold Path; decide +kernel
  rw [show X (u3_1 j)=77315+663552*j by unfold X u3_1; omega]
  exact liftAffine (z:=162) book (by decide) (by decide) j

theorem r3_1L (j : Nat) :
    Path (Y (u3_1 j)) 11 (27521+236196*j) 4 211 "OEEOOEOEEEE" := by
  have book : Path 695837 11 27521 4 211 "OEEOOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (u3_1 j)=695837+5971968*j by unfold Y u3_1; omega]
  exact liftAffine (z:=2916) book (by decide) (by decide) j

theorem r3_1R (j : Nat) :
    Path (X (u3_2 j)) 12 (27521+236196*j) 6 4391 "OEOEOEOEOEEO" := by
  have book : Path 154625 12 27521 6 4391 "OEOEOEOEOEEO" := by unfold Path; decide +kernel
  rw [show X (u3_2 j)=154625+1327104*j by unfold X u3_2; omega]
  exact liftAffine (z:=324) book (by decide) (by decide) j

theorem r3_2L (j : Nat) :
    Path (Y (u3_2 j)) 13 (13760+118098*j) 4 133 "OOEOEEOEEEEEE" := by
  have book : Path 1391627 13 13760 4 133 "OOEOEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (u3_2 j)=1391627+11943936*j by unfold Y u3_2; omega]
  exact liftAffine (z:=1458) book (by decide) (by decide) j

theorem r3_2R (j : Nat) :
    Path (X (u3_3 j)) 14 (13760+118098*j) 8 80051 "OEEOEOEEOOOEOO" := by
  have book : Path 34349 14 13760 8 80051 "OEEOEOEEOOOEOO" := by unfold Path; decide +kernel
  rw [show X (u3_3 j)=34349+294912*j by unfold X u3_3; omega]
  exact liftAffine (z:=18) book (by decide) (by decide) j

theorem r3_3L (j : Nat) :
    Path (Y (u3_3 j)) 15 (6878+59049*j) 6 13057 "OOOEEEEEOEEOOEE" := by
  have book : Path 309143 15 6878 6 13057 "OOOEEEEEOEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (u3_3 j)=309143+2654208*j by unfold Y u3_3; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r3_3R (j : Nat) :
    Path (Y (a3 j)) 6 (6878+59049*j) 3 65 "OEEOEO" := by
  have book : Path 16301 6 6878 3 65 "OEEOEO" := by unfold Path; decide +kernel
  rw [show Y (a3 j)=16301+139968*j by unfold Y a3; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem transfer3 (rem : Remaining0) (j : Nat) : Transfer (a (3+32*j)) := by
  rw [show a (3+32*j)=a3 j by unfold a a3; omega]
  intro hx
  have p1 : Transfer (u3_1 j) := by
    apply paySource rem <;> unfold u3_1 <;> omega
  have h1 := p1 ((meeting (r3_0L j) (r3_0R j)).mp hx)
  have p2 : Transfer (u3_2 j) := by
    apply paySource rem <;> unfold u3_2 <;> omega
  have h2 := p2 ((meeting (r3_1L j) (r3_1R j)).mp h1)
  have p3 : Transfer (u3_3 j) := by
    apply paySource rem <;> unfold u3_3 <;> omega
  have h3 := p3 ((meeting (r3_2L j) (r3_2R j)).mp h2)
  exact (meeting (r3_3L j) (r3_3R j)).mp h3

def a19 (j : Nat) := 3195+5184*j
def u19_1 (j : Nat) := 8521+13824*j
def u19_2 (j : Nat) := 242395+393216*j

theorem r19_0L (j : Nat) :
    Path (X (a19 j)) 0 (9587+15552*j) 0 0 "" := by
  have book : Path 9587 0 9587 0 0 "" := by unfold Path; decide +kernel
  rw [show X (a19 j)=9587+15552*j by unfold X a19; omega]
  exact liftAffine (z:=15552) book (by decide) (by decide) j

theorem r19_0R (j : Nat) :
    Path (X (u19_1 j)) 3 (9587+15552*j) 1 1 "OEE" := by
  have book : Path 25565 3 9587 1 1 "OEE" := by unfold Path; decide +kernel
  rw [show X (u19_1 j)=25565+41472*j by unfold X u19_1; omega]
  exact liftAffine (z:=5184) book (by decide) (by decide) j

theorem r19_1L (j : Nat) :
    Path (Y (u19_1 j)) 0 (230087+373248*j) 0 0 "" := by
  have book : Path 230087 0 230087 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (u19_1 j)=230087+373248*j by unfold Y u19_1; omega]
  exact liftAffine (z:=373248) book (by decide) (by decide) j

theorem r19_1R (j : Nat) :
    Path (X (u19_2 j)) 8 (230087+373248*j) 4 125 "OOEEOOEE" := by
  have book : Path 727187 8 230087 4 125 "OOEEOOEE" := by unfold Path; decide +kernel
  rw [show X (u19_2 j)=727187+1179648*j by unfold X u19_2; omega]
  exact liftAffine (z:=4608) book (by decide) (by decide) j

theorem r19_2L (j : Nat) :
    Path (Y (u19_2 j)) 17 (12134+19683*j) 5 69193 "OEEOEOEEEEOEEEEEO" := by
  have book : Path 6544685 17 12134 5 69193 "OEEOEOEEEEOEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (u19_2 j)=6544685+10616832*j by unfold Y u19_2; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r19_2R (j : Nat) :
    Path (Y (a19 j)) 6 (12134+19683*j) 2 11 "OEEOEE" := by
  have book : Path 86285 6 12134 2 11 "OEEOEE" := by unfold Path; decide +kernel
  rw [show Y (a19 j)=86285+139968*j by unfold Y a19; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem transfer19 (rem : Remaining0) (j : Nat) : Transfer (a (19+32*j)) := by
  rw [show a (19+32*j)=a19 j by unfold a a19; omega]
  intro hx
  have p1 : Transfer (u19_1 j) := by
    apply paySource rem <;> unfold u19_1 <;> omega
  have h1 := p1 ((meeting (r19_0L j) (r19_0R j)).mp hx)
  have p2 : Transfer (u19_2 j) := by
    apply paySource rem <;> unfold u19_2 <;> omega
  have h2 := p2 ((meeting (r19_1L j) (r19_1R j)).mp h1)
  exact (meeting (r19_2L j) (r19_2R j)).mp h2

def a7 (j : Nat) := 1251+2592*j
def u7_1 (j : Nat) := 23737+49152*j

theorem r7_0L (j : Nat) :
    Path (X (a7 j)) 4 (6338+13122*j) 3 23 "OOEO" := by
  have book : Path 3755 4 6338 3 23 "OOEO" := by unfold Path; decide +kernel
  rw [show X (a7 j)=3755+7776*j by unfold X a7; omega]
  exact liftAffine (z:=486) book (by decide) (by decide) j

theorem r7_0R (j : Nat) :
    Path (X (u7_1 j)) 13 (6338+13122*j) 6 6619 "OEEOEOEEOOOEE" := by
  have book : Path 71213 13 6338 6 6619 "OEEOEOEEOOOEE" := by unfold Path; decide +kernel
  rw [show X (u7_1 j)=71213+147456*j by unfold X u7_1; omega]
  exact liftAffine (z:=18) book (by decide) (by decide) j

theorem r7_1L (j : Nat) :
    Path (Y (u7_1 j)) 14 (9506+19683*j) 5 2987 "OOOEEEEEOEEOEE" := by
  have book : Path 640919 14 9506 5 2987 "OOOEEEEEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (u7_1 j)=640919+1327104*j by unfold Y u7_1; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r7_1R (j : Nat) :
    Path (Y (a7 j)) 5 (9506+19683*j) 2 19 "OEEEO" := by
  have book : Path 33797 5 9506 2 19 "OEEEO" := by unfold Path; decide +kernel
  rw [show Y (a7 j)=33797+69984*j by unfold Y a7; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem transfer7 (rem : Remaining0) (j : Nat) : Transfer (a (7+16*j)) := by
  rw [show a (7+16*j)=a7 j by unfold a a7; omega]
  intro hx
  have p1 : Transfer (u7_1 j) := by
    apply paySource rem <;> unfold u7_1 <;> omega
  have h1 := p1 ((meeting (r7_0L j) (r7_0R j)).mp hx)
  exact (meeting (r7_1L j) (r7_1R j)).mp h1

def a11 (j : Nat) := 1899+2592*j
def u11_1 (j : Nat) := 576427+786432*j
def u11_2 (j : Nat) := 1945443+2654208*j
def u11_3 (j : Nat) := 3693303+5038848*j
def u11_4 (j : Nat) := 19697619+26873856*j
def u11_5 (j : Nat) := 1094311+1492992*j
def u11_6 (j : Nat) := 60793+82944*j
def u11_7 (j : Nat) := 3890803+5308416*j

theorem r11_0L (j : Nat) :
    Path (X (a11 j)) 2 (12824+17496*j) 2 5 "OO" := by
  have book : Path 5699 2 12824 2 5 "OO" := by unfold Path; decide +kernel
  rw [show X (a11 j)=5699+7776*j by unfold X a11; omega]
  exact liftAffine (z:=1944) book (by decide) (by decide) j

theorem r11_0R (j : Nat) :
    Path (X (u11_1 j)) 15 (12824+17496*j) 5 1063 "OOEEEOEOOEEEEEE" := by
  have book : Path 1729283 15 12824 5 1063 "OOEEEOEOOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (u11_1 j)=1729283+2359296*j by unfold X u11_1; omega]
  exact liftAffine (z:=72) book (by decide) (by decide) j

theorem r11_1L (j : Nat) :
    Path (Y (u11_1 j)) 3 (5836331+7962624*j) 1 1 "OEE" := by
  have book : Path 15563549 3 5836331 1 1 "OEE" := by unfold Path; decide +kernel
  rw [show Y (u11_1 j)=15563549+21233664*j by unfold Y u11_1; omega]
  exact liftAffine (z:=2654208) book (by decide) (by decide) j

theorem r11_1R (j : Nat) :
    Path (X (u11_2 j)) 0 (5836331+7962624*j) 0 0 "" := by
  have book : Path 5836331 0 5836331 0 0 "" := by unfold Path; decide +kernel
  rw [show X (u11_2 j)=5836331+7962624*j by unfold X u11_2; omega]
  exact liftAffine (z:=7962624) book (by decide) (by decide) j

theorem r11_2L (j : Nat) :
    Path (Y (u11_2 j)) 7 (11079911+15116544*j) 3 121 "OEEEOEO" := by
  have book : Path 52526981 7 11079911 3 121 "OEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (u11_2 j)=52526981+71663616*j by unfold Y u11_2; omega]
  exact liftAffine (z:=559872) book (by decide) (by decide) j

theorem r11_2R (j : Nat) :
    Path (X (u11_3 j)) 0 (11079911+15116544*j) 0 0 "" := by
  have book : Path 11079911 0 11079911 0 0 "" := by unfold Path; decide +kernel
  rw [show X (u11_3 j)=11079911+15116544*j by unfold X u11_3; omega]
  exact liftAffine (z:=15116544) book (by decide) (by decide) j

theorem r11_3L (j : Nat) :
    Path (Y (u11_3 j)) 0 (99719201+136048896*j) 0 0 "" := by
  have book : Path 99719201 0 99719201 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (u11_3 j)=99719201+136048896*j by unfold Y u11_3; omega]
  exact liftAffine (z:=136048896) book (by decide) (by decide) j

theorem r11_3R (j : Nat) :
    Path (X (u11_4 j)) 4 (99719201+136048896*j) 3 23 "OOEO" := by
  have book : Path 59092859 4 99719201 3 23 "OOEO" := by unfold Path; decide +kernel
  rw [show X (u11_4 j)=59092859+80621568*j by unfold X u11_4; omega]
  exact liftAffine (z:=5038848) book (by decide) (by decide) j

theorem r11_4L (j : Nat) :
    Path (Y (u11_4 j)) 9 (3116225+4251528*j) 1 1 "OEEEEEEEE" := by
  have book : Path 531835733 9 3116225 1 1 "OEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (u11_4 j)=531835733+725594112*j by unfold Y u11_4; omega]
  exact liftAffine (z:=1417176) book (by decide) (by decide) j

theorem r11_4R (j : Nat) :
    Path (X (u11_5 j)) 8 (3116225+4251528*j) 5 395 "OOOEEOEO" := by
  have book : Path 3282935 8 3116225 5 395 "OOOEEOEO" := by unfold Path; decide +kernel
  rw [show X (u11_5 j)=3282935+4478976*j by unfold X u11_5; omega]
  exact liftAffine (z:=17496) book (by decide) (by decide) j

theorem r11_5L (j : Nat) :
    Path (Y (u11_5 j)) 11 (389528+531441*j) 3 85 "OEOEEEOEEEE" := by
  have book : Path 29546417 11 389528 3 85 "OEOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (u11_5 j)=29546417+40310784*j by unfold Y u11_5; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) j

theorem r11_5R (j : Nat) :
    Path (X (u11_6 j)) 10 (389528+531441*j) 7 9425 "OEEOEOOOOO" := by
  have book : Path 182381 10 389528 7 9425 "OEEOEOOOOO" := by unfold Path; decide +kernel
  rw [show X (u11_6 j)=182381+248832*j by unfold X u11_6; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem r11_6L (j : Nat) :
    Path (Y (u11_6 j)) 8 (1558079+2125764*j) 5 491 "OOOEEEOO" := by
  have book : Path 1641431 8 1558079 5 491 "OOOEEEOO" := by unfold Path; decide +kernel
  rw [show Y (u11_6 j)=1641431+2239488*j by unfold Y u11_6; omega]
  exact liftAffine (z:=8748) book (by decide) (by decide) j

theorem r11_6R (j : Nat) :
    Path (X (u11_7 j)) 14 (1558079+2125764*j) 7 3479 "OOEOOOEOEOEEEE" := by
  have book : Path 11672411 14 1558079 7 3479 "OOEOOOEOEOEEEE" := by unfold Path; decide +kernel
  rw [show X (u11_7 j)=11672411+15925248*j by unfold X u11_7; omega]
  exact liftAffine (z:=972) book (by decide) (by decide) j

theorem r11_7L (j : Nat) :
    Path (Y (u11_7 j)) 16 (43280+59049*j) 3 2153 "OEEEEOEEEEEOEEEE" := by
  have book : Path 105051701 16 43280 3 2153 "OEEEEOEEEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (u11_7 j)=105051701+143327232*j by unfold Y u11_7; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem r11_7R (j : Nat) :
    Path (Y (a11 j)) 5 (43280+59049*j) 3 49 "OEEOO" := by
  have book : Path 51293 5 43280 3 49 "OEEOO" := by unfold Path; decide +kernel
  rw [show Y (a11 j)=51293+69984*j by unfold Y a11; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem transfer11 (rem : Remaining0) (j : Nat) : Transfer (a (11+16*j)) := by
  rw [show a (11+16*j)=a11 j by unfold a a11; omega]
  intro hx
  have p1 : Transfer (u11_1 j) := by
    apply paySource rem <;> unfold u11_1 <;> omega
  have h1 := p1 ((meeting (r11_0L j) (r11_0R j)).mp hx)
  have p2 : Transfer (u11_2 j) := by
    apply paySource rem <;> unfold u11_2 <;> omega
  have h2 := p2 ((meeting (r11_1L j) (r11_1R j)).mp h1)
  have p3 : Transfer (u11_3 j) := by
    apply paySource rem <;> unfold u11_3 <;> omega
  have h3 := p3 ((meeting (r11_2L j) (r11_2R j)).mp h2)
  have p4 : Transfer (u11_4 j) := by
    apply paySource rem <;> unfold u11_4 <;> omega
  have h4 := p4 ((meeting (r11_3L j) (r11_3R j)).mp h3)
  have p5 : Transfer (u11_5 j) := by
    apply paySource rem <;> unfold u11_5 <;> omega
  have h5 := p5 ((meeting (r11_4L j) (r11_4R j)).mp h4)
  have p6 : Transfer (u11_6 j) := by
    apply paySource rem <;> unfold u11_6 <;> omega
  have h6 := p6 ((meeting (r11_5L j) (r11_5R j)).mp h5)
  have p7 : Transfer (u11_7 j) := by
    apply paySource rem <;> unfold u11_7 <;> omega
  have h7 := p7 ((meeting (r11_6L j) (r11_6R j)).mp h6)
  exact (meeting (r11_7L j) (r11_7R j)).mp h7

def a15 (j : Nat) := 2547+2592*j
def u15_1 (j : Nat) := 72469+73728*j
def u15_2 (j : Nat) := 386503+393216*j
def u15_3 (j : Nat) := 1739265+1769472*j
def u15_4 (j : Nat) := 31306783+31850496*j
def u15_5 (j : Nat) := 19811323+20155392*j
def u15_6 (j : Nat) := 108703+110592*j
def u15_7 (j : Nat) := 978333+995328*j
def u15_8 (j : Nat) := 1739257+1769472*j
def u15_9 (j : Nat) := 7826659+7962624*j
def u15_10 (j : Nat) := 289875+294912*j

theorem r15_0L (j : Nat) :
    Path (X (a15 j)) 1 (11465+11664*j) 1 1 "O" := by
  have book : Path 7643 1 11465 1 1 "O" := by unfold Path; decide +kernel
  rw [show X (a15 j)=7643+7776*j by unfold X a15; omega]
  exact liftAffine (z:=3888) book (by decide) (by decide) j

theorem r15_0R (j : Nat) :
    Path (X (u15_1 j)) 9 (11465+11664*j) 3 37 "OEOEOEEEE" := by
  have book : Path 217409 9 11465 3 37 "OEOEOEEEE" := by unfold Path; decide +kernel
  rw [show X (u15_1 j)=217409+221184*j by unfold X u15_1; omega]
  exact liftAffine (z:=432) book (by decide) (by decide) j

theorem r15_1L (j : Nat) :
    Path (Y (u15_1 j)) 8 (206369+209952*j) 3 23 "OOEOEEEE" := by
  have book : Path 1956683 8 206369 3 23 "OOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (u15_1 j)=1956683+1990656*j by unfold Y u15_1; omega]
  exact liftAffine (z:=7776) book (by decide) (by decide) j

theorem r15_1R (j : Nat) :
    Path (X (u15_2 j)) 12 (206369+209952*j) 6 3905 "OOOEEEOEOEEO" := by
  have book : Path 1159511 12 206369 6 3905 "OOOEEEOEOEEO" := by unfold Path; decide +kernel
  rw [show X (u15_2 j)=1159511+1179648*j by unfold X u15_2; omega]
  exact liftAffine (z:=288) book (by decide) (by decide) j

theorem r15_2L (j : Nat) :
    Path (Y (u15_2 j)) 8 (1100630+1119744*j) 3 53 "OEOEEOEE" := by
  have book : Path 10435601 8 1100630 3 53 "OEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (u15_2 j)=10435601+10616832*j by unfold Y u15_2; omega]
  exact liftAffine (z:=41472) book (by decide) (by decide) j

theorem r15_2R (j : Nat) :
    Path (X (u15_3 j)) 7 (1100630+1119744*j) 3 121 "OEEEOEO" := by
  have book : Path 5217797 7 1100630 3 121 "OEEEOEO" := by unfold Path; decide +kernel
  rw [show X (u15_3 j)=5217797+5308416*j by unfold X u15_3; omega]
  exact liftAffine (z:=41472) book (by decide) (by decide) j

theorem r15_3L (j : Nat) :
    Path (Y (u15_3 j)) 6 (178301918+181398528*j) 5 227 "OOOOEO" := by
  have book : Path 46960175 6 178301918 5 227 "OOOOEO" := by unfold Path; decide +kernel
  rw [show Y (u15_3 j)=46960175+47775744*j by unfold Y u15_3; omega]
  exact liftAffine (z:=746496) book (by decide) (by decide) j

theorem r15_3R (j : Nat) :
    Path (X (u15_4 j)) 7 (178301918+181398528*j) 5 211 "OOOOOEE" := by
  have book : Path 93920351 7 178301918 5 211 "OOOOOEE" := by unfold Path; decide +kernel
  rw [show X (u15_4 j)=93920351+95551488*j by unfold X u15_4; omega]
  exact liftAffine (z:=746496) book (by decide) (by decide) j

theorem r15_4L (j : Nat) :
    Path (Y (u15_4 j)) 14 (37610561+38263752*j) 6 7055 "OEOOEEEOEEOOEE" := by
  have book : Path 845283161 14 37610561 6 7055 "OEOOEEEOEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (u15_4 j)=845283161+859963392*j by unfold Y u15_4; omega]
  exact liftAffine (z:=52488) book (by decide) (by decide) j

theorem r15_4R (j : Nat) :
    Path (X (u15_5 j)) 7 (37610561+38263752*j) 4 157 "OOEEOEO" := by
  have book : Path 59433971 7 37610561 4 157 "OOEEOEO" := by unfold Path; decide +kernel
  rw [show X (u15_5 j)=59433971+60466176*j by unfold X u15_5; omega]
  exact liftAffine (z:=472392) book (by decide) (by decide) j

theorem r15_5L (j : Nat) :
    Path (Y (u15_5 j)) 10 (4701320+4782969*j) 2 11 "OEEOEEEEEE" := by
  have book : Path 534905741 10 4701320 2 11 "OEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (u15_5 j)=534905741+544195584*j by unfold Y u15_5; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) j

theorem r15_5R (j : Nat) :
    Path (X (u15_6 j)) 12 (4701320+4782969*j) 10 78281 "OOOOOEEOOOOO" := by
  have book : Path 326111 12 4701320 10 78281 "OOOOOEEOOOOO" := by unfold Path; decide +kernel
  rw [show X (u15_6 j)=326111+331776*j by unfold X u15_6; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem r15_6L (j : Nat) :
    Path (Y (u15_6 j)) 0 (2935001+2985984*j) 0 0 "" := by
  have book : Path 2935001 0 2935001 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (u15_6 j)=2935001+2985984*j by unfold Y u15_6; omega]
  exact liftAffine (z:=2985984) book (by decide) (by decide) j

theorem r15_6R (j : Nat) :
    Path (X (u15_7 j)) 0 (2935001+2985984*j) 0 0 "" := by
  have book : Path 2935001 0 2935001 0 0 "" := by unfold Path; decide +kernel
  rw [show X (u15_7 j)=2935001+2985984*j by unfold X u15_7; omega]
  exact liftAffine (z:=2985984) book (by decide) (by decide) j

theorem r15_7L (j : Nat) :
    Path (Y (u15_7 j)) 10 (2089469+2125764*j) 4 365 "OOEEEEOOEE" := by
  have book : Path 26415011 10 2089469 4 365 "OOEEEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (u15_7 j)=26415011+26873856*j by unfold Y u15_7; omega]
  exact liftAffine (z:=26244) book (by decide) (by decide) j

theorem r15_7R (j : Nat) :
    Path (X (u15_8 j)) 14 (2089469+2125764*j) 8 51443 "OEEOEOOEOEOOEO" := by
  have book : Path 5217773 14 2089469 8 51443 "OEEOEOOEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (u15_8 j)=5217773+5308416*j by unfold X u15_8; omega]
  exact liftAffine (z:=324) book (by decide) (by decide) j

theorem r15_8L (j : Nat) :
    Path (Y (u15_8 j)) 5 (39622466+40310784*j) 3 19 "OOOEE" := by
  have book : Path 46959959 5 39622466 3 19 "OOOEE" := by unfold Path; decide +kernel
  rw [show Y (u15_8 j)=46959959+47775744*j by unfold Y u15_8; omega]
  exact liftAffine (z:=1492992) book (by decide) (by decide) j

theorem r15_8R (j : Nat) :
    Path (X (u15_9 j)) 4 (39622466+40310784*j) 3 23 "OOEO" := by
  have book : Path 23479979 4 39622466 3 23 "OOEO" := by unfold Path; decide +kernel
  rw [show X (u15_9 j)=23479979+23887872*j by unfold X u15_9; omega]
  exact liftAffine (z:=1492992) book (by decide) (by decide) j

theorem r15_9L (j : Nat) :
    Path (Y (u15_9 j)) 13 (2089466+2125764*j) 4 619 "OEEEOEOEOEEEE" := by
  have book : Path 211319813 13 2089466 4 619 "OEEEOEOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (u15_9 j)=211319813+214990848*j by unfold Y u15_9; omega]
  exact liftAffine (z:=26244) book (by decide) (by decide) j

theorem r15_9R (j : Nat) :
    Path (X (u15_10 j)) 13 (2089466+2125764*j) 9 37231 "OOEOOEOOOOEEO" := by
  have book : Path 869627 13 2089466 9 37231 "OOEOOEOOOOEEO" := by unfold Path; decide +kernel
  rw [show X (u15_10 j)=869627+884736*j by unfold X u15_10; omega]
  exact liftAffine (z:=108) book (by decide) (by decide) j

theorem r15_10L (j : Nat) :
    Path (Y (u15_10 j)) 10 (68789+69984*j) 2 131 "OEEEEEEOEE" := by
  have book : Path 7826645 10 68789 2 131 "OEEEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (u15_10 j)=7826645+7962624*j by unfold Y u15_10; omega]
  exact liftAffine (z:=7776) book (by decide) (by decide) j

theorem r15_10R (j : Nat) :
    Path (Y (a15 j)) 0 (68789+69984*j) 0 0 "" := by
  have book : Path 68789 0 68789 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (a15 j)=68789+69984*j by unfold Y a15; omega]
  exact liftAffine (z:=69984) book (by decide) (by decide) j

theorem transfer15 (rem : Remaining0) (j : Nat) : Transfer (a (15+16*j)) := by
  rw [show a (15+16*j)=a15 j by unfold a a15; omega]
  intro hx
  have p1 : Transfer (u15_1 j) := by
    apply paySource rem <;> unfold u15_1 <;> omega
  have h1 := p1 ((meeting (r15_0L j) (r15_0R j)).mp hx)
  have p2 : Transfer (u15_2 j) := by
    apply paySource rem <;> unfold u15_2 <;> omega
  have h2 := p2 ((meeting (r15_1L j) (r15_1R j)).mp h1)
  have p3 : Transfer (u15_3 j) := by
    apply paySource rem <;> unfold u15_3 <;> omega
  have h3 := p3 ((meeting (r15_2L j) (r15_2R j)).mp h2)
  have p4 : Transfer (u15_4 j) := by
    apply paySource rem <;> unfold u15_4 <;> omega
  have h4 := p4 ((meeting (r15_3L j) (r15_3R j)).mp h3)
  have p5 : Transfer (u15_5 j) := by
    apply paySource rem <;> unfold u15_5 <;> omega
  have h5 := p5 ((meeting (r15_4L j) (r15_4R j)).mp h4)
  have p6 : Transfer (u15_6 j) := by
    apply paySource rem <;> unfold u15_6 <;> omega
  have h6 := p6 ((meeting (r15_5L j) (r15_5R j)).mp h5)
  have p7 : Transfer (u15_7 j) := by
    apply paySource rem <;> unfold u15_7 <;> omega
  have h7 := p7 ((meeting (r15_6L j) (r15_6R j)).mp h6)
  have p8 : Transfer (u15_8 j) := by
    apply paySource rem <;> unfold u15_8 <;> omega
  have h8 := p8 ((meeting (r15_7L j) (r15_7R j)).mp h7)
  have p9 : Transfer (u15_9 j) := by
    apply paySource rem <;> unfold u15_9 <;> omega
  have h9 := p9 ((meeting (r15_8L j) (r15_8R j)).mp h8)
  have p10 : Transfer (u15_10 j) := by
    apply paySource rem <;> unfold u15_10 <;> omega
  have h10 := p10 ((meeting (r15_9L j) (r15_9R j)).mp h9)
  exact (meeting (r15_10L j) (r15_10R j)).mp h10

theorem transferFamily (rem : Remaining0) (n : Nat) : Transfer (a n) := by
  have phases : n%2=0 ∨ n%4=1 ∨ n%32=3 ∨ n%32=19 ∨
      n%16=7 ∨ n%16=11 ∨ n%16=15 := by omega
  rcases phases with h | h | h | h | h | h | h
  · rw [show n=0+2*(n/2) by omega]
    exact transfer0 rem (n/2)
  · rw [show n=1+4*(n/4) by omega]
    exact transfer1 rem (n/4)
  · rw [show n=3+32*(n/32) by omega]
    exact transfer3 rem (n/32)
  · rw [show n=19+32*(n/32) by omega]
    exact transfer19 rem (n/32)
  · rw [show n=7+16*(n/16) by omega]
    exact transfer7 rem (n/16)
  · rw [show n=11+16*(n/16) by omega]
    exact transfer11 rem (n/16)
  · rw [show n=15+16*(n/16) by omega]
    exact transfer15 rem (n/16)

theorem support_iff (i : Nat) : Removed i ↔ i%2=1 ∧ i%81=36 := by
  constructor
  · rintro ⟨j,rfl⟩
    unfold a
    omega
  · rintro ⟨odd,phase⟩
    refine ⟨i/162,?_⟩
    unfold a
    omega

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0Phase63.Remaining0 := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 no59 no1 no63
  by_cases hit : Removed i
  · rcases hit with ⟨j,rfl⟩
    exact transferFamily rem j
  · exact rem i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 no59 no1 no63 hit

theorem remaining_iff : CollatzResidualBase0Rank0Phase63.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 no59 no1 no63 _ =>
    old i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 noH3 no59 no1 no63,
    restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0Phase63.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔
      (∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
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
        (∀ p, i≠Base0Lift59Direct.a59 p) → (∀ n, i≠a1 n) → ¬CollatzResidualBase0Rank0Phase63.Removed i → ¬Removed i → Transfer i) :=
  convergence_iff_remaining

theorem transferK1 (rem : Remaining0) (n : Nat) : Transfer (9+54*n) := by
  have to63 := restore rem
  have to1 := CollatzResidualBase0Rank0Phase63.restore to63
  have phases : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases phases with h | h | h
  · rw [show 9+54*n=a1 (n/3) by unfold a1; omega]
    exact Base0Lift1Direct.transferFamily to1 (n/3)
  · rw [show 9+54*n=CollatzResidualBase0Rank0Phase63.a (n/3) by
      unfold CollatzResidualBase0Rank0Phase63.a; omega]
    exact CollatzResidualBase0Rank0Phase63.transferFamily to63 (n/3)
  · rw [show 9+54*n=a (n/3) by unfold a; omega]
    exact transferFamily rem (n/3)

private theorem prefix117 {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (eq : i=117) : False := by
  cases pre <;> omega

private theorem first_phase (q : Nat) : Base0K1L15.a q%32=17 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

theorem fresh117 :
    let i := 117
    i%2=1 ∧ Eligible0 i ∧ i%32≠15 ∧ ¬Base0Direct27.Direct i ∧
    ¬Excluded i ∧ i%128≠103 ∧ ¬Base0K1FirstCut.Retired i ∧
    ¬Base0K1Q0.Removed i ∧ ¬Base0K1Q3.Removed i ∧ ¬Base0K1Q6.Removed i ∧
    ¬Base0K1Direct17.Removed i ∧ ¬Base0K1L15.Removed i ∧
    ¬Base0K1L15Odds.Removed i ∧ ¬Base0K1L15Even24.Removed i ∧
    ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed i ∧
    ¬Base0K1L15Even12.Removed i ∧
    ¬CollatzResidualBase0Rank0K1L15Exit147.Removed i ∧
    ¬Base0K1Q9.Removed i ∧ ¬Base0Reserve15.Removed i ∧
    ¬Base0Corte58Q12.Removed58 i ∧ ¬Base0Corte58Q12.RemovedQ12 i ∧
    ¬Base0Q12H5H4R0.Removed i ∧ ¬Base0Q12H4RPos.Removed i ∧
    ¬Base0Q12H3_52.Removed i ∧ (∀ p, i ≠ a59 p) ∧ (∀ n, i ≠ a1 n) ∧
      ¬CollatzResidualBase0Rank0Phase63.Removed i ∧ Removed i := by
  dsimp only
  refine ⟨by decide, ?_, by decide, ?_, ?_, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨m,eq⟩
      omega
    · rintro ⟨m,eq⟩
      omega
    · rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,k,d,eq,book,_⟩)
      · omega
      · have multiple : 81*b+25=32*(4^k*d) := by simpa [Nat.mul_assoc] using book
        omega
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    exact prefix117 pre rfl
  · intro hit
    have := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    omega
  · intro hit
    have := Base0K1FirstCut.retired_phase hit
    omega
  · intro hit
    have := Base0K1Q0.removed_phase hit
    omega
  · intro hit
    have := Base0K1Q3.removed_phase hit
    omega
  · intro hit
    have := Base0K1Q6.removed_phase hit
    omega
  · intro hit
    have := Base0K1L15.direct17_phase hit
    omega
  · intro hit
    have := Base0K1L15.removed_phase hit
    omega
  · intro hit
    have := Base0K1L15Odds.removed_phase hit
    omega
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    change 117=Base0K1L15.a q at eq
    have phase := first_phase q
    rw [←eq] at phase
    omega
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    change 117=Base0K1L15.a q at eq
    have phase := first_phase q
    rw [←eq] at phase
    omega
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    change 117=Base0K1L15.a q at eq
    have phase := first_phase q
    rw [←eq] at phase
    omega
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    change 117=Base0K1L15.a q at eq
    have phase := first_phase q
    rw [←eq] at phase
    omega
  · intro hit
    have := Base0K1Q9.removedPhase hit
    omega
  · intro hit
    have := Base0Reserve15.removedPhase hit
    omega
  · intro hit
    have := Base0Corte58Q12.removed58Phase hit
    omega
  · intro hit
    have := Base0Corte58Q12.removedQ12Phase hit
    omega
  · intro hit
    have := Base0Q12H5H4R0.removedPhase hit
    omega
  · intro hit
    have := Base0Q12H4RPos.removedPhase hit
    omega
  · intro hit
    have := Base0Q12H3_52.removedPhase hit
    omega
  · intro p eq
    unfold a59 at eq
    simp only [Nat.reducePow] at eq
    omega
  · exact (outside_support_iff (i:=117) (by decide)).mpr (by decide)

  · intro hit
    have phase := (CollatzResidualBase0Rank0Phase63.support_iff 117).mp hit
    omega
  · exact ⟨0,rfl⟩

end CollatzResidualBase0Rank0Phase117
