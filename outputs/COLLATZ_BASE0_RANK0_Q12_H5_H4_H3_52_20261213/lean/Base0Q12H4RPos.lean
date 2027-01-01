import CollatzResidualBase0Rank0Q12H5H4R0

namespace Base0Q12H4RPos

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals TerrasClock
open CollatzResidualBase0W768Complete (liftAffine)
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def z (n : Nat) := 46+64*n
def a (n : Nat) := 4295785526165111877297+5976745079881894723584*n
def b (n : Nat) := 2545650682171918149511+3541774862152233910272*n
def cidx (n : Nat) := 275862638540411636535+383808888404050968576*n
def d (n : Nat) := 2982680592621966563563+4149816476691431697408*n
def e (n : Nat) := 127426255231704368427+177288702931066945536*n
def f (n : Nat) := 3310351662484939638429+4605706660848611622912*n
def t (n : Nat) := 8493649031333646972023+11817250826203334794572*n

theorem ax (n : Nat) :
    Path (X (a n)) 14 (191139382847556552647+265933054396600418304*n) 5 18449
      "OEEEEEOEOEEOEO" := by
  have book : Path 12887356578495335631893 14 191139382847556552647 5 18449
      "OEEEEEOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (a n)=12887356578495335631893+17930235239645684170752*n by
    unfold X a; omega]
  exact liftAffine (z:=1094374709451030528) book (by decide) (by decide) n

theorem bx (n : Nat) :
    Path (X (b n)) 18 (191139382847556552647+265933054396600418304*n) 8 257033
      "OOOEEEEEEOEOEOOOEE" := by
  have book : Path 7636952046515754448535 18 191139382847556552647 8 257033
      "OOOEEEEEEOEOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (b n)=7636952046515754448535+10625324586456701730816*n by
    unfold X b; omega]
  exact liftAffine (z:=40532396646334464) book (by decide) (by decide) n

theorem bY (n : Nat) :
    Path (Y (b n)) 58 (441878606314365416825+614787626176508399616*n) 32 124860511459462703
      "OEOEEOOOOEOEOOOEOEEEOOOOOOEEEOOOEOOOOEOEEOEOEEOEEOEOOEEOEE" := by
  have book : Path 68732568418641790036817 58 441878606314365416825 32 124860511459462703
      "OEOEEOOOOEOEOOOEOEEEOOOOOOEEEOOOEOOOOEOEEOEOEEOEEOEOOEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (b n)=68732568418641790036817+95627921278110315577344*n by
    unfold Y b; omega]
  exact liftAffine (z:=331776) book (by decide) (by decide) n

theorem cx (n : Nat) :
    Path (X (cidx n)) 12 (441878606314365416825+614787626176508399616*n) 7 4691
      "OOOEOOEOEEEO" := by
  have book : Path 827587915621234909607 12 441878606314365416825 7 4691
      "OOOEOOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (cidx n)=827587915621234909607+1151426665212152905728*n by
    unfold X cidx; omega]
  exact liftAffine (z:=281110025686560768) book (by decide) (by decide) n

theorem cy (n : Nat) :
    Path (Y (cidx n)) 18 (5033273500049568576014+7002815304416790989376*n) 11 898661
      "OEOEOOOOOEEEOEOOEO" := by
  have book : Path 7448291240591114186465 18 5033273500049568576014 11 898661
      "OEOEOOOOOEEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (cidx n)=7448291240591114186465+10362839986909376151552*n by
    unfold Y cidx; omega]
  exact liftAffine (z:=39531097362172608) book (by decide) (by decide) n

theorem dx (n : Nat) :
    Path (X (d n)) 4 (5033273500049568576014+7002815304416790989376*n) 2 5
      "OOEE" := by
  have book : Path 8948041777865899690691 4 5033273500049568576014 2 5
      "OOEE" := by
    unfold Path
    decide +kernel
  rw [show X (d n)=8948041777865899690691+12449449430074295092224*n by
    unfold X d; omega]
  exact liftAffine (z:=778090589379643443264) book (by decide) (by decide) n

theorem dy (n : Nat) :
    Path (Y (d n)) 8 (25480947094000940916071+35451752478610004383716*n) 4 275
      "OEEOOEEO" := by
  have book : Path 80532376000793097216221 8 25480947094000940916071 4 275
      "OEEOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (d n)=80532376000793097216221+112045044870668655830016*n by
    unfold Y d; omega]
  exact liftAffine (z:=437675956526049436836) book (by decide) (by decide) n

theorem ay (n : Nat) :
    Path (Y (a n)) 64 (8493649031333646972023+11817250826203334794572*n) 38 5927484912834604697
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEE" := by
  have book : Path 115986209206458020687039 64 8493649031333646972023 38 5927484912834604697
      "OOOOOOEOEEOOEEEOOOOOOEEOOOOOEOEOOOOOOEEOEEOOEOOOOEOOEEEEOEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a n)=115986209206458020687039+161372117156811157536768*n by
    unfold Y a; omega]
  exact liftAffine (z:=8748) book (by decide) (by decide) n

theorem ax1 (n : Nat) :
    Path (X (a n)) 34 (3587910149181800486+4991874990165983232*n) 14 11127993107
      "OEEEEEOEOEEOEOOOOEOEOEOOEEEEEOEEEO" := by
  have book : Path 12887356578495335631893 34 3587910149181800486 14 11127993107
      "OEEEEEOEOEEOEOOOOEOEOEOOEEEEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (a n)=12887356578495335631893+17930235239645684170752*n by
    unfold X a; omega]
  exact liftAffine (z:=1043677052928) book (by decide) (by decide) n

theorem ex (n : Nat) :
    Path (X (e n)) 21 (3587910149181800486+4991874990165983232*n) 9 1530583
      "OOEEEOEEOOEEEEOOEOOEE" := by
  have book : Path 382278765695113105283 21 3587910149181800486 9 1530583
      "OOEEEOEEOOEEEEOOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (e n)=382278765695113105283+531866108793200836608*n by
    unfold X e; omega]
  exact liftAffine (z:=253613523861504) book (by decide) (by decide) n

theorem ey (n : Nat) :
    Path (Y (e n)) 50 (209719729168732024004+291783971017366291224*n) 29 9143303889824729
      "OEEOOEOOOEOOOEOOOOOOEOOEEEEEOEEOEOEEEOOEOEEOOOOOEO" := by
  have book : Path 3440508891256017947549 50 209719729168732024004 29 9143303889824729
      "OEEOOEOOOEOOOEOOOOOOEOOEEEEEOEEOEOEEEOOEOEEOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (e n)=3440508891256017947549+4786794979138807529472*n by
    unfold Y e; omega]
  exact liftAffine (z:=4251528) book (by decide) (by decide) n

theorem fx (n : Nat) :
    Path (X (f n)) 23 (209719729168732024004+291783971017366291224*n) 11 29445949
      "OEOOEEEEEEEOOEEOOOOOOEE" := by
  have book : Path 9931054987454818915289 23 209719729168732024004 11 29445949
      "OEOOEEEEEEEOOEEOOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (f n)=9931054987454818915289+13817119982545834868736*n by
    unfold X f; omega]
  exact liftAffine (z:=1647129056757192) book (by decide) (by decide) n

theorem fy (n : Nat) :
    Path (Y (f n)) 24 (8493649031333646972022+11817250826203334794572*n) 13 33122983
      "OOEEEEOOOOOEOEEOEOEOEOOE" := by
  have book : Path 89379494887093370237603 24 8493649031333646972022 13 33122983
      "OOEEEEOOOOOEOEEOEOEOEOOE" := by
    unfold Path
    decide +kernel
  rw [show Y (f n)=89379494887093370237603+124354079842912513818624*n by
    unfold Y f; omega]
  exact liftAffine (z:=7412080755407364) book (by decide) (by decide) n

-- Parametric odd-run and restoration lemmas follow.

def Removed (i : Nat) : Prop := ∃ n, i=a n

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
    ¬Base0Q12H5H4R0.Removed i → ¬Removed i → Transfer i

theorem aIndex (n : Nat) : a n=Base0Corte58Q12.aQ (z n) := by
  unfold a z Base0Corte58Q12.aQ
  omega

theorem removedPhase {i : Nat} (hit : Removed i) : i%32=17 := by
  rcases hit with ⟨n,rfl⟩
  unfold a
  omega

def SourcePhase (i : Nat) : Prop :=
  i%128=7 ∨ i%128=55 ∨ i%128=107 ∨ i%128=43 ∨ i%128=29

private theorem sourceEligible (i : Nat) (phase : SourcePhase i)
    (ternary : i%3≠2) : Eligible0 i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold SourcePhase at phase
    omega
  · rintro ⟨m,hm⟩
    unfold SourcePhase at phase
    omega
  · rintro (⟨c,_,_,entry,_,_⟩ | ⟨c,k,d,entry,book,_⟩)
    · unfold SourcePhase at phase
      omega
    · have only29 : i%128=29 := by
        unfold SourcePhase at phase
        omega
      have modular : (81*c+25)%32=16 := by omega
      rw [Nat.mul_assoc] at book
      omega

private theorem sourceNotHigh {i q' : Nat}
    (eq : i=Base0K1L15.a q') (phase : i%32≠17) : False := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
  omega

theorem sourceTransfer (rem : Remaining0) (i : Nat)
    (phase : SourcePhase i) (ternary : i%3≠2) : Transfer i := by
  have odd : i%2=1 := by unfold SourcePhase at phase; omega
  have no15 : i%32≠15 := by unfold SourcePhase at phase; omega
  have no17 : i%32≠17 := by unfold SourcePhase at phase; omega
  have no103 : i%128≠103 := by unfold SourcePhase at phase; omega
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer _ direct
  · have no45 : ¬Excluded i := by
      intro hit
      have ph := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
      unfold SourcePhase at phase
      omega
    have noOld : ¬Base0K1FirstCut.Retired i := by
      intro hit
      have ph := Base0K1FirstCut.retired_phase hit
      omega
    have noQ0 : ¬Base0K1Q0.Removed i := by
      intro hit
      have ph := Base0K1Q0.removed_phase hit
      omega
    have noQ3 : ¬Base0K1Q3.Removed i := by
      intro hit
      have ph := Base0K1Q3.removed_phase hit
      omega
    have noQ6 : ¬Base0K1Q6.Removed i := by
      intro hit
      have ph := Base0K1Q6.removed_phase hit
      omega
    have noD17 : ¬Base0K1Direct17.Removed i := by
      intro hit
      have ph := Base0K1L15.direct17_phase hit
      omega
    have noL15 : ¬Base0K1L15.Removed i := by
      intro hit
      have ph := Base0K1L15.removed_phase hit
      omega
    have noOdds : ¬Base0K1L15Odds.Removed i := by
      intro hit
      have ph := Base0K1L15Odds.removed_phase hit
      omega
    have no24 : ¬Base0K1L15Even24.Removed i := by
      rintro ⟨q,h,d',s,k,δ,eq,_⟩
      exact sourceNotHigh eq no17
    have noAdaptive : ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed i := by
      rintro ⟨q,h,d',s,k,δ,eq,_⟩
      exact sourceNotHigh eq no17
    have no12 : ¬Base0K1L15Even12.Removed i := by
      rintro ⟨q,h,d',s,k,δ,eq,_⟩
      exact sourceNotHigh eq no17
    have noExit : ¬CollatzResidualBase0Rank0K1L15Exit147.Removed i := by
      rintro ⟨q,h,d',s,k,δ,eq,_⟩
      exact sourceNotHigh eq no17
    have noQ9 : ¬Base0K1Q9.Removed i := by
      intro hit
      have ph := Base0K1Q9.removedPhase hit
      omega
    have noReserve : ¬Base0Reserve15.Removed i := by
      intro hit
      have ph := Base0Reserve15.removedPhase hit
      omega
    have no58 : ¬Base0Corte58Q12.Removed58 i := by
      intro hit
      have ph := Base0Corte58Q12.removed58Phase hit
      omega
    have noQ12 : ¬Base0Corte58Q12.RemovedQ12 i := by
      intro hit
      have ph := Base0Corte58Q12.removedQ12Phase hit
      omega
    have noPrior : ¬Base0Q12H5H4R0.Removed i := by
      intro hit
      have ph := Base0Q12H5H4R0.removedPhase hit
      omega
    have noNew : ¬Removed i := by
      intro hit
      have ph := removedPhase hit
      omega
    exact rem i odd (sourceEligible i phase ternary) no15 direct no45 no103
      noOld noQ0 noQ3 noQ6 noD17 noL15 noOdds no24 noAdaptive no12
      noExit noQ9 noReserve no58 noQ12 noPrior noNew

theorem prices (n : Nat) :
    b n<a n ∧ cidx n<a n ∧ d n<a n ∧ e n<a n ∧ f n<a n := by
  unfold a b cidx d e f
  omega

theorem positiveSources (n : Nat) :
    0<b n ∧ 0<cidx n ∧ 0<d n ∧ 0<e n ∧ 0<f n := by
  unfold b cidx d e f
  omega

theorem payB (rem : Remaining0) (n : Nat) : Transfer (b n) :=
  sourceTransfer rem _ (by unfold b SourcePhase; omega) (by unfold b; omega)
theorem payC (rem : Remaining0) (n : Nat) : Transfer (cidx n) :=
  sourceTransfer rem _ (by unfold cidx SourcePhase; omega) (by unfold cidx; omega)
theorem payD (rem : Remaining0) (n : Nat) : Transfer (d n) :=
  sourceTransfer rem _ (by unfold d SourcePhase; omega) (by unfold d; omega)
theorem payE (rem : Remaining0) (n : Nat) : Transfer (e n) :=
  sourceTransfer rem _ (by unfold e SourcePhase; omega) (by unfold e; omega)
theorem payF (rem : Remaining0) (n : Nat) : Transfer (f n) :=
  sourceTransfer rem _ (by unfold f SourcePhase; omega) (by unfold f; omega)

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

theorem carryD (rem : Remaining0) (n : Nat)
    (hx : Converges (X (a n))) : Converges (Y (d n)) := by
  have hbX := (meeting (ax n) (bx n)).mp hx
  have hbY := payB rem n hbX
  have hcX := (meeting (bY n) (cx n)).mp hbY
  have hcY := payC rem n hcX
  have hdX := (meeting (cy n) (dx n)).mp hcY
  exact payD rem n hdX

theorem carryF (rem : Remaining0) (n : Nat)
    (hx : Converges (X (a n))) : Converges (Y (f n)) := by
  have heX := (meeting (ax1 n) (ex n)).mp hx
  have heY := payE rem n heX
  have hfX := (meeting (ey n) (fx n)).mp heY
  exact payF rem n hfX

private theorem fromPath {x j y s B : Nat} {w : String}
    (p : Path x j y s B w) : Base0Direct27.Book x j y s B :=
  ⟨p.1, p.2.1, p.2.2.1⟩

private theorem composeBook {x y z j k s o B D : Nat}
    (p : Base0Direct27.Book x j y s B)
    (q : Base0Direct27.Book y k z o D) :
    Base0Direct27.Book x (j+k) z (s+o) (3^o*B+2^j*D) := by
  obtain ⟨hx, hxs, hxB⟩ := p
  obtain ⟨hy, hys, hyB⟩ := q
  exact ⟨by rw [orbit_add, hx, hy],
    by rw [oddCount_add, hx, hxs, hys],
    by rw [additive_add, hx, hys, hxB, hyB]⟩

private theorem eeTail (m : Nat) : Path (8+12*m) 2 (2+3*m) 0 0 "EE" := by
  have book : Path 8 2 2 0 0 "EE" := by unfold Path; decide +kernel
  exact liftAffine (z:=3) book (by decide) (by decide) m

private theorem eoTail (m : Nat) : Path (2+4*m) 2 (2+3*m) 1 2 "EO" := by
  have book : Path 2 2 2 1 2 "EO" := by unfold Path; decide +kernel
  exact liftAffine (z:=1) book (by decide) (by decide) m

theorem shiftedSuffix {s h c : Nat} (entry : s+1=2^(h+1)*c)
    (positive : 0<c) (phase : (3^(h+1)*c)%4=1) :
    let L := 3^(h+1)*c
    Base0Direct27.Book s (h+3) ((L-1)/4) (h+1)
      (Base0Direct27.oddCost (h+1)) ∧
    Base0Direct27.Book (s-1) (h+3) ((L-1)/4) (h+1)
      (6*Base0Direct27.oddCost h+2^(h+2)) := by
  dsimp only
  let u := 3^h*c
  let L := 3^(h+1)*c
  let m := (L-9)/12
  have uPos : 0<u := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have LForm : L=3*u := by dsimp [L,u]; rw [Nat.pow_succ]; ac_rfl
  have mForm : L=12*m+9 := by dsimp [m]; omega
  have start : s=2^(h+1)*c-1 := by omega
  have left := Base0Direct27.oddPrefix (h+1) c positive
  rw [← start] at left
  have leftEnd : 3^(h+1)*c-1=8+12*m := by dsimp [L] at mForm; omega
  rw [leftEnd] at left
  have tailLeft := eeTail m
  have meet : 2+3*m=(L-1)/4 := by omega
  rw [meet] at tailLeft
  have leftBook := composeBook (fromPath left) (fromPath tailLeft)
  have halfPos : 0<2^h*c := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have halfStart : s-1=2*(2^h*c-1) := by
    have pow : 2^(h+1)*c=2*(2^h*c) := by rw [Nat.pow_succ]; ac_rfl
    omega
  have first := Base0K1Direct17.evenTail (2^h*c-1)
  rw [← halfStart] at first
  have oddRun := Base0Direct27.oddPrefix h c positive
  have middle := composeBook (fromPath first) (fromPath oddRun)
  have rightEnd : 3^h*c-1=2+4*m := by dsimp [u] at LForm; omega
  rw [rightEnd] at middle
  have tailRight := eoTail m
  rw [meet] at tailRight
  have rightBook := composeBook middle (fromPath tailRight)
  constructor
  · simpa [Nat.add_assoc] using leftBook
  · have powEq : 2^(h+2)=2^(1+h)*2 := by
      rw [show h+2=(1+h)+1 by omega, Nat.pow_succ]
    have costEq : 3*(2*Base0Direct27.oddCost h)+2^(1+h)*2 =
        6*Base0Direct27.oddCost h+2^(h+2) := by rw [powEq]; omega
    have clockEq : 1+h+2=h+3 := by omega
    have oddsEq : 0+h+1=h+1 := by omega
    have fullCost :
        3^1*(3^h*0+2^1*Base0Direct27.oddCost h)+2^(1+h)*2 =
        6*Base0Direct27.oddCost h+2^(h+2) := by
      simpa only [show (3:Nat)^1=3 by decide, show (2:Nat)^1=2 by decide,
        Nat.mul_zero, Nat.zero_add] using costEq
    rw [clockEq, oddsEq, fullCost] at rightBook
    exact rightBook

private theorem aPrefix (n : Nat) :
    Base0Direct27.Book (Y (a n)) 64 (t n) 38 5927484912834604697 :=
  fromPath (ay n)

private theorem dPrefix (n : Nat) :
    Base0Direct27.Book (Y (d n)) 8 (3*t n+2) 4 275 := by
  have p := fromPath (dy n)
  have eq : 25480947094000940916071+35451752478610004383716*n=3*t n+2 := by
    unfold t; omega
  rw [eq] at p
  exact p

private theorem fPrefix (n : Nat) :
    Base0Direct27.Book (Y (f n)) 24 (t n-1) 13 33122983 := by
  have p := fromPath (fy n)
  have eq : 8493649031333646972022+11817250826203334794572*n=t n-1 := by
    unfold t; omega
  rw [eq] at p
  exact p

theorem normalBooks (n k c : Nat) (entry : t n+1=2^k*c)
    (odd : c%2=1) (phase : (3^k*c)%4=3) :
    let L := 3^k*c
    Base0Direct27.Book (Y (a n)) (66+k) ((3*L-1)/4) (39+k)
      (3^(k+1)*5927484912834604697+
        2^64*(3*Base0Direct27.oddCost k+2^(k+1))) ∧
    Base0Direct27.Book (Y (d n)) (10+k) ((3*L-1)/4) (4+k)
      (3^k*275+2^8*Base0Direct27.oddCost k) := by
  dsimp only
  obtain ⟨large, small⟩ := Base0Direct27.suffixBooks entry odd phase
  have ayBook := composeBook (aPrefix n) small
  have dyBook := composeBook (dPrefix n) large
  constructor
  · simpa only [show 64+(k+2)=66+k by omega,
      show 38+(k+1)=39+k by omega] using ayBook
  · simpa only [show 8+(k+2)=10+k by omega,
      show 4+k=4+k by rfl] using dyBook

theorem shiftedBooks (n h c : Nat) (entry : t n+1=2^(h+1)*c)
    (positive : 0<c) (phase : (3^(h+1)*c)%4=1) :
    let L := 3^(h+1)*c
    Base0Direct27.Book (Y (a n)) (67+h) ((L-1)/4) (39+h)
      (3^(h+1)*5927484912834604697+
        2^64*Base0Direct27.oddCost (h+1)) ∧
    Base0Direct27.Book (Y (f n)) (27+h) ((L-1)/4) (14+h)
      (3^(h+1)*33122983+
        2^24*(6*Base0Direct27.oddCost h+2^(h+2))) := by
  dsimp only
  obtain ⟨left,right⟩ := shiftedSuffix entry positive phase
  have ayBook := composeBook (aPrefix n) left
  have fyBook := composeBook (fPrefix n) right
  constructor
  · simpa only [show 64+(h+3)=67+h by omega,
      show 38+(h+1)=39+h by omega] using ayBook
  · simpa only [show 24+(h+3)=27+h by omega,
      show 13+(h+1)=14+h by omega] using fyBook

private theorem oddDecomp : ∀ m : Nat, 0<m →
    ∃ k c, m=2^k*c ∧ c%2=1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro positive
    by_cases odd : m%2=1
    · exact ⟨0,m,by simp,odd⟩
    · have even : m%2=0 := by omega
      have halfLt : m/2<m := by omega
      have halfPos : 0<m/2 := by omega
      obtain ⟨k,c,entry,oddC⟩ := ih (m/2) halfLt halfPos
      refine ⟨k+1,c,?_,oddC⟩
      have twice : m=2*(m/2) := by omega
      rw [twice,entry,Nat.pow_succ]
      ac_rfl

theorem oddRunEntry (n : Nat) :
    ∃ k c, 2≤k ∧ t n+1=2^k*c ∧ c%2=1 := by
  obtain ⟨k,c,entry,odd⟩ := oddDecomp (t n+1) (by unfold t; omega)
  have four : (t n+1)%4=0 := by unfold t; omega
  have lower : 2≤k := by
    cases k with
    | zero => simp at entry; omega
    | succ k =>
      cases k with
      | zero => simp at entry; omega
      | succ k => omega
  exact ⟨k,c,lower,entry,odd⟩

theorem h4Guard (n : Nat) :
    16 ∣ Base0Corte58Q12.V (z n) ∧ ¬32 ∣ Base0Corte58Q12.V (z n) := by
  constructor
  · rw [Nat.dvd_iff_mod_eq_zero]
    unfold Base0Corte58Q12.V z
    omega
  · intro hit
    have residue := Nat.dvd_iff_mod_eq_zero.mp hit
    unfold Base0Corte58Q12.V z at residue
    omega

theorem nextCut (n h c : Nat) (entry : t n+1=2^(h+2)*c) :
    orbit (Y (a n)) 65+1=3*(2^(h+1)*c) := by
  have oddT : t n%2=1 := by unfold t; omega
  have atCut : orbit (Y (a n)) 65=shortcut (t n) := by
    rw [orbit_succ,(ay n).1]
    rfl
  have step := shortcut_odd oddT
  have scale : 2^(h+2)*c=2*(2^(h+1)*c) := by
    rw [show h+2=(h+1)+1 by omega, Nat.pow_succ]
    ac_rfl
  rw [atCut]
  omega

theorem positiveReserve (n : Nat) :
    ∃ h c, c%2=1 ∧ orbit (Y (a n)) 65+1=3*(2^(h+1)*c) := by
  obtain ⟨k,c,lower,entry,odd⟩ := oddRunEntry n
  refine ⟨k-2,c,odd,?_⟩
  apply nextCut
  simpa only [show k-2+2=k by omega] using entry

private theorem bookConv {x y k o B : Nat}
    (p : Base0Direct27.Book x k y o B) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

theorem transferFamily (rem : Remaining0) (n : Nat) : Transfer (a n) := by
  obtain ⟨k,c,kBound,entry,odd⟩ := oddRunEntry n
  have positive : 0<c := by omega
  have oddL : (3^k*c)%2=1 := by
    rw [Nat.mul_mod, Nat.pow_mod]
    simp [odd]
  by_cases phase : (3^k*c)%4=3
  · obtain ⟨aBook,dBook⟩ := normalBooks n k c entry odd phase
    intro hx
    exact (bookConv aBook).mpr ((bookConv dBook).mp (carryD rem n hx))
  · have phase1 : (3^k*c)%4=1 := by omega
    obtain ⟨h,rfl⟩ : ∃ h, k=h+1 := ⟨k-1, by omega⟩
    obtain ⟨aBook,fBook⟩ := shiftedBooks n h c entry positive phase1
    intro hx
    exact (bookConv aBook).mpr ((bookConv fBook).mp (carryF rem n hx))

theorem selector (rem : Remaining0) (z' : Nat) (phase : z'%64=46) :
    Transfer (Base0Corte58Q12.aQ z') := by
  have form : ∃ n, z'=z n := by
    refine ⟨z'/64, ?_⟩
    unfold z
    omega
  obtain ⟨n,rfl⟩ := form
  rw [←aIndex n]
  exact transferFamily rem n

theorem restore (rem : Remaining0) : Base0Q12H5H4R0.Remaining0 := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior
  by_cases hit : Removed i
  · rcases hit with ⟨n,rfl⟩
    exact transferFamily rem n
  · exact rem i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
      noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
      no58 noQ12 noPrior hit

theorem fresh (n : Nat) :
    Base0Corte58Q12.PriorFresh (a n) ∧
    ¬Base0Corte58Q12.Removed58 (a n) ∧
    ¬Base0Corte58Q12.RemovedQ12 (a n) ∧
    ¬Base0Q12H5H4R0.Removed (a n) ∧ Removed (a n) := by
  have index := aIndex n
  refine ⟨?_, ?_, ?_, ?_, ⟨n,rfl⟩⟩
  · rw [index]
    exact Base0Corte58Q12.priorFreshQ (z n)
  · rw [index]
    exact CollatzResidualBase0Rank0Corte58Q12.noRemoved58 (z n)
  · intro hit
    rw [index] at hit
    have div := (CollatzResidualBase0Rank0Corte58Q12.removedQ12_iff (z n)).mp hit
    obtain ⟨j,eq⟩ := (Base0Corte58Q12.reserve12_iff (z n)).mp div
    unfold z at eq
    omega
  · intro hit
    rw [index] at hit
    have delta := (CollatzResidualBase0Rank0Q12H5H4R0.removed_iff (z n)).mp hit
    unfold Base0Q12H5H4R0.Delta z at delta
    omega

end Base0Q12H4RPos
