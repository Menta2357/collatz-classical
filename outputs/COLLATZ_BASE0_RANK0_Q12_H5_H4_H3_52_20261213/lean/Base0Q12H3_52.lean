import Base0Q12H4RPos

namespace Base0Q12H3_52

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals TerrasClock
open CollatzResidualBase0W768Complete (liftAffine)
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def z (n : Nat) := 6+16*n
def a (n : Nat) := 560319851238927675057+1494186269970473680896*n
def e (n : Nat) := 16620815899787527467+44322175732766736384*n
def f (n : Nat) := 431784999454557374109+1151426665212152905728*n
def t (n : Nat) := 2215734529913125450831+5908625413101667397286*n

theorem ax1 (n : Nat) :
    Path (X (a n)) 34 (467988280328060966+1247968747541495808*n) 14 11127993107
      "OEEEEEOEOEEOEOOOOEOEOEOOEEEEEOEEEO" := by
  have book : Path 1680959553716783025173 34 467988280328060966 14 11127993107
      "OEEEEEOEOEEOEOOOOEOEOEOOEEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (a n)=1680959553716783025173+4482558809911421042688*n by
    unfold X a; omega]
  exact liftAffine (z:=260919263232) book (by decide) (by decide) n

theorem ex (n : Nat) :
    Path (X (e n)) 21 (467988280328060966+1247968747541495808*n) 9 1530583
      "OOEEEOEEOOEEEEOOEOOEE" := by
  have book : Path 49862447699362582403 21 467988280328060966 9 1530583
      "OOEEEOEEOOEEEEOOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (e n)=49862447699362582403+132966527198300209152*n by
    unfold X e; omega]
  exact liftAffine (z:=63403380965376) book (by decide) (by decide) n

theorem ey (n : Nat) :
    Path (Y (e n)) 50 (27354747282878091989+72945992754341572806*n) 29 9143303889824729
      "OEEOOEOOOEOOOEOOOOOOEOOEEEEEOEEOEOEEEOOEOEEOOOOOEO" := by
  have book : Path 448762029294263241629 50 27354747282878091989 29 9143303889824729
      "OEEOOEOOOEOOOEOOOOOOEOOEEEEEOEEOEOEEEOOEOEEOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (e n)=448762029294263241629+1196698744784701882368*n by
    unfold Y e; omega]
  exact liftAffine (z:=1062882) book (by decide) (by decide) n

theorem fx (n : Nat) :
    Path (X (f n)) 23 (27354747282878091989+72945992754341572806*n) 11 29445949
      "OEOOEEEEEEEOOEEOOOOOOEE" := by
  have book : Path 1295354998363672122329 23 27354747282878091989 11 29445949
      "OEOOEEEEEEEOOEEOOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (f n)=1295354998363672122329+3454279995636458717184*n by
    unfold X f; omega]
  exact liftAffine (z:=411782264189298) book (by decide) (by decide) n

theorem ay (n : Nat) :
    Path (Y (a n)) 63 (2215734529913125450831+5908625413101667397286*n) 38 5927484912834604697
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEE" := by
  have book : Path 15128635983451047226559 63 2215734529913125450831 38 5927484912834604697
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a n)=15128635983451047226559+40343029289202789384192*n by
    unfold Y a; omega]
  exact liftAffine (z:=4374) book (by decide) (by decide) n

theorem fy (n : Nat) :
    Path (Y (f n)) 23 (2215734529913125450829+5908625413101667397286*n) 13 33122983
      "OOEEEEOOOOOEOEEOEOEOEOO" := by
  have book : Path 11658194985273049100963 23 2215734529913125450829 13 33122983
      "OOEEEEOOOOOEOEEOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (f n)=11658194985273049100963+31088519960728128454656*n by
    unfold Y f; omega]
  exact liftAffine (z:=3706040377703682) book (by decide) (by decide) n

-- Parametric odd-run and restoration lemmas follow.

def G (i : Nat) : Prop :=
  i%2=1 ∧ i%32≠15 ∧ i%32≠17 ∧ i%64≠45 ∧
  i%128≠103 ∧ i%128≠127

instance decidableG (i : Nat) : Decidable (G i) := by
  unfold G
  infer_instance

def GoodResidues : List Nat :=
  (List.range 128).filter (fun i => decide (G i))

theorem goodResiduesExact : GoodResidues =
    [1,3,5,7,9,11,13,19,21,23,25,27,29,31,33,35,37,39,41,43,
      51,53,55,57,59,61,63,65,67,69,71,73,75,77,83,85,87,89,
      91,93,95,97,99,101,105,107,115,117,119,121,123,125] := by
  decide +kernel

theorem goodResiduesCount : GoodResidues.length=52 := by
  rw [goodResiduesExact]
  decide

theorem goodPeriodic (i : Nat) : G i ↔ G (i%128) := by
  have m2 : (i%128)%2=i%2 := Nat.mod_mod_of_dvd i (by decide : 2 ∣ 128)
  have m32 : (i%128)%32=i%32 := Nat.mod_mod_of_dvd i (by decide : 32 ∣ 128)
  have m64 : (i%128)%64=i%64 := Nat.mod_mod_of_dvd i (by decide : 64 ∣ 128)
  simp only [G,m2,m32,m64,Nat.mod_mod]

theorem goodIffResidue (i : Nat) : G i ↔ i%128 ∈ GoodResidues := by
  rw [goodPeriodic]
  simp [GoodResidues,Nat.mod_lt]

def Removed (index : Nat) : Prop :=
  ∃ j h u i, index=a j ∧ t j+1=2^(h+3)*u ∧ u%2=1 ∧
    3^(h+1)*u=4*i+3 ∧ G i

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
    ¬Removed i → Transfer i

theorem aIndex (j : Nat) : a j=Base0Corte58Q12.aQ (z j) := by
  unfold a z Base0Corte58Q12.aQ
  omega

theorem h3Guard (j : Nat) :
    8 ∣ Base0Corte58Q12.V (z j) ∧ ¬16 ∣ Base0Corte58Q12.V (z j) := by
  constructor
  · rw [Nat.dvd_iff_mod_eq_zero]
    unfold Base0Corte58Q12.V z
    omega
  · intro hit
    have residue := Nat.dvd_iff_mod_eq_zero.mp hit
    unfold Base0Corte58Q12.V z at residue
    omega

theorem removedPhase {index : Nat} (hit : Removed index) : index%32=17 := by
  rcases hit with ⟨j,h,u,i,rfl,_⟩
  unfold a
  omega

theorem prices (j : Nat) : 0<e j ∧ e j<a j ∧ 0<f j ∧ f j<a j := by
  unfold e f a
  omega

theorem sourceG (j : Nat) : G (e j) ∧ G (f j) ∧ e j%3=0 ∧ f j%3=0 := by
  unfold G e f
  omega

private theorem sourceNotHigh {w q' : Nat}
    (eq : w=Base0K1L15.a q') (no17 : w%32≠17) : False := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
  omega

theorem sourceTransfer (rem : Remaining0) (w : Nat)
    (guard : G w) (three : w%3=0) : Transfer w := by
  obtain ⟨odd,no15,no17,no45,no103,no127⟩ := guard
  by_cases neighbor : Fusion701Pruned.NeighborGuard w
  · rcases neighbor with ⟨c,k,u,eq,_,_⟩ | ⟨c,k,u,eq,book,phase⟩
    · omega
    · rw [eq]
      exact (Base0Neighbors.base0_odd_transfer Fusion701Cobertura.stable
        c k u book phase).mp
  · by_cases direct : Base0Direct27.Direct w
    · exact Base0Direct27.transfer _ direct
    · have eligible : Eligible0 w := by
        refine ⟨?_, ?_, neighbor⟩
        · rintro ⟨m,eq⟩
          omega
        · rintro ⟨m,eq⟩
          omega
      have no45 : ¬Excluded w := by
        intro hit
        have ph := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
        omega
      have noOld : ¬Base0K1FirstCut.Retired w := by
        intro hit
        have ph := Base0K1FirstCut.retired_phase hit
        omega
      have noQ0 : ¬Base0K1Q0.Removed w := by
        intro hit
        have ph := Base0K1Q0.removed_phase hit
        omega
      have noQ3 : ¬Base0K1Q3.Removed w := by
        intro hit
        have ph := Base0K1Q3.removed_phase hit
        omega
      have noQ6 : ¬Base0K1Q6.Removed w := by
        intro hit
        have ph := Base0K1Q6.removed_phase hit
        omega
      have noD17 : ¬Base0K1Direct17.Removed w := by
        intro hit
        have ph := Base0K1L15.direct17_phase hit
        omega
      have noL15 : ¬Base0K1L15.Removed w := by
        intro hit
        have ph := Base0K1L15.removed_phase hit
        omega
      have noOdds : ¬Base0K1L15Odds.Removed w := by
        intro hit
        have ph := Base0K1L15Odds.removed_phase hit
        omega
      have no24 : ¬Base0K1L15Even24.Removed w := by
        rintro ⟨q,h,d',s,k,δ,eq,_⟩
        exact sourceNotHigh eq no17
      have noAdaptive : ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed w := by
        rintro ⟨q,h,d',s,k,δ,eq,_⟩
        exact sourceNotHigh eq no17
      have no12 : ¬Base0K1L15Even12.Removed w := by
        rintro ⟨q,h,d',s,k,δ,eq,_⟩
        exact sourceNotHigh eq no17
      have noExit : ¬CollatzResidualBase0Rank0K1L15Exit147.Removed w := by
        rintro ⟨q,h,d',s,k,δ,eq,_⟩
        exact sourceNotHigh eq no17
      have noQ9 : ¬Base0K1Q9.Removed w := by
        intro hit
        have ph := Base0K1Q9.removedPhase hit
        omega
      have noReserve : ¬Base0Reserve15.Removed w := by
        intro hit
        have ph := Base0Reserve15.removedPhase hit
        omega
      have no58 : ¬Base0Corte58Q12.Removed58 w := by
        intro hit
        have ph := Base0Corte58Q12.removed58Phase hit
        omega
      have noQ12 : ¬Base0Corte58Q12.RemovedQ12 w := by
        intro hit
        have ph := Base0Corte58Q12.removedQ12Phase hit
        omega
      have noPrior : ¬Base0Q12H5H4R0.Removed w := by
        intro hit
        have ph := Base0Q12H5H4R0.removedPhase hit
        omega
      have noH4 : ¬Base0Q12H4RPos.Removed w := by
        intro hit
        have ph := Base0Q12H4RPos.removedPhase hit
        omega
      have noNew : ¬Removed w := by
        intro hit
        have ph := removedPhase hit
        omega
      exact rem w odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
        noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
        no58 noQ12 noPrior noH4 noNew

theorem payE (rem : Remaining0) (j : Nat) : Transfer (e j) := by
  exact sourceTransfer rem (e j) (sourceG j).1 (sourceG j).2.2.1

theorem payF (rem : Remaining0) (j : Nat) : Transfer (f j) := by
  exact sourceTransfer rem (f j) (sourceG j).2.1 (sourceG j).2.2.2

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

theorem carryF (rem : Remaining0) (j : Nat)
    (hx : Converges (X (a j))) : Converges (Y (f j)) := by
  have heX := (meeting (ax1 j) (ex j)).mp hx
  have heY := payE rem j heX
  have hfX := (meeting (ey j) (fx j)).mp heY
  exact payF rem j hfX

private theorem fromPath {x k y o B : Nat} {word : String}
    (p : Path x k y o B word) : Base0Direct27.Book x k y o B :=
  ⟨p.1,p.2.1,p.2.2.1⟩

private theorem composeBook {x y z k l o p B C : Nat}
    (left : Base0Direct27.Book x k y o B)
    (right : Base0Direct27.Book y l z p C) :
    Base0Direct27.Book x (k+l) z (o+p) (3^p*B+2^k*C) := by
  obtain ⟨hx,hxo,hxB⟩ := left
  obtain ⟨hy,hyo,hyB⟩ := right
  exact ⟨by rw [orbit_add,hx,hy],
    by rw [oddCount_add,hx,hxo,hyo],
    by rw [additive_add,hx,hyo,hxB,hyB]⟩

private theorem aPrefix (j : Nat) :
    Base0Direct27.Book (Y (a j)) 63 (t j) 38 5927484912834604697 :=
  fromPath (ay j)

private theorem fPrefix (j : Nat) :
    Base0Direct27.Book (Y (f j)) 23 (t j-2) 13 33122983 := by
  have p := fromPath (fy j)
  have eq : 2215734529913125450829+5908625413101667397286*j=t j-2 := by
    unfold t; omega
  rw [eq] at p
  exact p

private theorem oeeTail (m : Nat) : Path (5+8*m) 3 (2+3*m) 1 1 "OEE" := by
  have book : Path 5 3 2 1 1 "OEE" := by unfold Path; decide +kernel
  exact liftAffine (z:=1) book (by decide) (by decide) m

private theorem eoTail (m : Nat) : Path (2+4*m) 2 (2+3*m) 1 2 "EO" := by
  have book : Path 2 2 2 1 2 "EO" := by unfold Path; decide +kernel
  exact liftAffine (z:=1) book (by decide) (by decide) m

def leftCost (h : Nat) : Nat :=
  3^1*(3^h*1+2^3*Base0Direct27.oddCost h)+2^(3+h)*2

theorem leftCost_closed (h : Nat) :
    leftCost h=3^(h+3)-2^(h+3) := by
  have oddBalance : ∀ h : Nat,
      Base0Direct27.oddCost h+2^h=3^h := by
    intro r
    induction r with
    | zero => decide
    | succ r ih =>
      simp only [Base0Direct27.oddCost,Nat.pow_succ]
      omega
  have p3 : 3^(h+3)=27*3^h := by
    rw [Nat.pow_add,show (3:Nat)^3=27 by decide]
    ac_rfl
  have p2 : 2^(h+3)=8*2^h := by
    rw [Nat.pow_add,show (2:Nat)^3=8 by decide]
    ac_rfl
  have p2b : 2^(3+h)*2=16*2^h := by
    rw [show 3+h=h+3 by omega,p2]
    omega
  have balance : leftCost h+2^(h+3)=3^(h+3) := by
    unfold leftCost
    rw [p3,p2,p2b]
    have cost := oddBalance h
    omega
  omega

theorem suffixBooks {s h u i : Nat} (entry : s+1=2^(h+3)*u)
    (odd : u%2=1) (meet : 3^(h+1)*u=4*i+3) :
    Base0Direct27.Book (s-2) (h+5) (X i) (h+2) (leftCost h) ∧
    Base0Direct27.Book s (h+5) (Y i) (h+4)
      (3*Base0Direct27.oddCost (h+3)+2^(h+4)) := by
  let M := 3^(h+1)*u
  let L := 3^(h+3)*u
  have positive : 0<u := by omega
  have MForm : M=4*i+3 := meet
  have LForm : L=9*M := by
    dsimp [L,M]
    rw [show h+3=(h+1)+2 by omega, Nat.pow_add,
      show (3:Nat)^2=9 by decide]
    ac_rfl
  have phase : L%4=3 := by omega
  have targetY : (3*L-1)/4=Y i := by unfold Y; omega
  have right := (Base0Direct27.suffixBooks entry odd phase).2
  rw [targetY] at right
  let v := 2^h*u
  let m := v-1
  have vPos : 0<v := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have scale : 2^(h+3)*u=8*v := by
    dsimp [v]
    rw [Nat.pow_add, show (2:Nat)^3=8 by decide]
    ac_rfl
  have startEq : s-2=5+8*m := by dsimp [m]; omega
  have midMul : 2^h*(3*u)=3*v := by dsimp [v]; ac_rfl
  have midEq : 2+3*m=2^h*(3*u)-1 := by dsimp [m]; omega
  have first := oeeTail m
  rw [←startEq,midEq] at first
  have oddRun := Base0Direct27.oddPrefix h (3*u) (by omega)
  have middle := composeBook (fromPath first) (fromPath oddRun)
  have endMul : 3^h*(3*u)=M := by
    dsimp [M]
    rw [Nat.pow_succ]
    ac_rfl
  have endEq : 3^h*(3*u)-1=2+4*i := by omega
  rw [endEq] at middle
  have tail := eoTail i
  have xEq : 2+3*i=X i := by unfold X; omega
  rw [xEq] at tail
  have left := composeBook middle (fromPath tail)
  constructor
  · simpa only [leftCost,show 3+h+2=h+5 by omega,
      show 1+h+1=h+2 by omega] using left
  · simpa only [show h+3+2=h+5 by omega,
      show h+3+1=h+4 by omega] using right

theorem absoluteBooks (j h u i : Nat) (entry : t j+1=2^(h+3)*u)
    (odd : u%2=1) (meet : 3^(h+1)*u=4*i+3) :
    Base0Direct27.Book (Y (f j)) (28+h) (X i) (15+h)
      (3^(h+2)*33122983+2^23*leftCost h) ∧
    Base0Direct27.Book (Y (a j)) (68+h) (Y i) (42+h)
      (3^(h+4)*5927484912834604697+
        2^63*(3*Base0Direct27.oddCost (h+3)+2^(h+4))) := by
  obtain ⟨left,right⟩ := suffixBooks entry odd meet
  have leftAbs := composeBook (fPrefix j) left
  have rightAbs := composeBook (aPrefix j) right
  constructor
  · simpa only [show 23+(h+5)=28+h by omega,
      show 13+(h+2)=15+h by omega] using leftAbs
  · simpa only [show 63+(h+5)=68+h by omega,
      show 38+(h+4)=42+h by omega] using rightAbs

private theorem bookConv {x y k o B : Nat}
    (p : Base0Direct27.Book x k y o B) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

theorem transportPhysical (j h u i : Nat) (entry : t j+1=2^(h+3)*u)
    (odd : u%2=1) (meet : 3^(h+1)*u=4*i+3)
    (payI : Transfer i) : Converges (Y (f j)) → Converges (Y (a j)) := by
  obtain ⟨left,right⟩ := absoluteBooks j h u i entry odd meet
  intro hf
  have hxi := (bookConv left).mp hf
  exact (bookConv right).mpr (payI hxi)

theorem transportGeneral (rem : Remaining0) (j h u i : Nat)
    (entry : t j+1=2^(h+3)*u) (odd : u%2=1)
    (meet : 3^(h+1)*u=4*i+3) (payI : Transfer i) :
    Transfer (a j) := by
  intro hx
  exact transportPhysical j h u i entry odd meet payI (carryF rem j hx)

theorem transferFamily (rem : Remaining0) (j h u i : Nat)
    (entry : t j+1=2^(h+3)*u) (odd : u%2=1)
    (meet : 3^(h+1)*u=4*i+3) (guard : G i) : Transfer (a j) := by
  have threePow : 3^(h+1)*u=3*(3^h*u) := by
    rw [Nat.pow_succ]
    ac_rfl
  have three : i%3=0 := by omega
  exact transportGeneral rem j h u i entry odd meet
    (sourceTransfer rem i guard three)

theorem selector (rem : Remaining0) {index : Nat}
    (hit : Removed index) : Transfer index := by
  rcases hit with ⟨j,h,u,i,rfl,entry,odd,meet,guard⟩
  exact transferFamily rem j h u i entry odd meet guard

theorem restore (rem : Remaining0) : Base0Q12H4RPos.Remaining0 := by
  intro index odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4
  by_cases hit : Removed index
  · exact selector rem hit
  · exact rem index odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior noH4 hit

theorem fresh {index : Nat} (hit : Removed index) :
    Base0Corte58Q12.PriorFresh index ∧
    ¬Base0Corte58Q12.Removed58 index ∧
    ¬Base0Corte58Q12.RemovedQ12 index ∧
    ¬Base0Q12H5H4R0.Removed index ∧
    ¬Base0Q12H4RPos.Removed index := by
  rcases hit with ⟨j,h,u,i,rfl,entry,odd,meet,guard⟩
  have index := aIndex j
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [index]
    exact Base0Corte58Q12.priorFreshQ (z j)
  · rw [index]
    exact CollatzResidualBase0Rank0Corte58Q12.noRemoved58 (z j)
  · intro old
    rw [index] at old
    have high := (CollatzResidualBase0Rank0Corte58Q12.removedQ12_iff (z j)).mp old
    obtain ⟨n,eq⟩ := (Base0Corte58Q12.reserve12_iff (z j)).mp high
    unfold z at eq
    omega
  · intro old
    rw [index] at old
    have delta := (CollatzResidualBase0Rank0Q12H5H4R0.removed_iff (z j)).mp old
    unfold Base0Q12H5H4R0.Delta z at delta
    omega
  · rintro ⟨n,eq⟩
    have aEq : Base0Corte58Q12.aQ (z j)=
        Base0Corte58Q12.aQ (Base0Q12H4RPos.z n) := by
      rw [←aIndex j,←Base0Q12H4RPos.aIndex n]
      exact eq
    have zEq : z j=Base0Q12H4RPos.z n := by
      unfold Base0Corte58Q12.aQ at aEq
      omega
    unfold z Base0Q12H4RPos.z at zEq
    omega

theorem freshWitness : Removed (a 75880) := by
  refine ⟨75880,3,7005448626260694300492383,
    141860334681779059584970755,rfl,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem witnessAbove : a 75880 < 141860334681779059584970755 := by
  decide +kernel

end Base0Q12H3_52
