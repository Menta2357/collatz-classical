import Front4bWideOverrunClassify

namespace CollatzCharacterBridge.Front4bAdaptiveRecharge

open StagedCylinder (Segment compose)
open Front4bWideOverrun (Progress consumePhaseOne)
open TwosCompression (Twos)

set_option maxHeartbeats 650000
set_option maxRecDepth 16000

/-- Pairs in physical order, with their two distinct weights and exact cost. -/
inductive WeakPairs (start : Nat) : Nat → Nat → Nat → Nat → Prop where
  | nil : WeakPairs start start 0 0 0
  | ones {x y m n C : Nat} :
      WeakPairs start x m n C → Segment x y 2 2 5 →
        WeakPairs start y (m+1) n (9*C+2^(2*m+3*n)*5)
  | mixed {x y m n C k : Nat} :
      WeakPairs start x m n C → Segment x y 2 3 k → k≤7 →
        WeakPairs start y m (n+1) (9*C+2^(2*m+3*n)*k)

theorem weakBook {Z X m n C : Nat} (physical : WeakPairs Z X m n C) :
    Segment Z X (2*(m+n)) (2*m+3*n) C := by
  induction physical with
  | nil => exact ⟨A2Header.Physical.refl _, by simp⟩
  | @ones x y m n C word last ih =>
    have r : 2*(m+n)+2=2*((m+1)+n) := by omega
    have s : 2*m+3*n+2=2*(m+1)+3*n := by omega
    simpa only [r,s] using compose ih last
  | @mixed x y m n C k word last price ih =>
    have r : 2*(m+n)+2=2*(m+(n+1)) := by omega
    have s : 2*m+3*n+3=2*m+3*(n+1) := by omega
    simpa only [r,s] using compose ih last

private theorem chainLe {a b c d X Y Z : Nat} (first : a*Y≤b*Z)
    (second : c*X≤d*Y) : (a*c)*X≤(b*d)*Z := by
  calc
    (a*c)*X = a*(c*X) := by ac_rfl
    _ ≤ a*(d*Y) := Nat.mul_le_mul_left a second
    _ = d*(a*Y) := by ac_rfl
    _ ≤ d*(b*Z) := Nat.mul_le_mul_left d first
    _ = (b*d)*Z := by ac_rfl

/-- Use a common shift for both orientations of the mixed pair. -/
theorem weakHeight {Z X m n C : Nat} (physical : WeakPairs Z X m n C) :
    (4^m*8^n)*(X+7) ≤ (9^m*9^n)*(Z+7) := by
  induction physical with
  | nil => simp
  | @ones x y m n C word last ih =>
    have book : 4*y=9*x+5 := last.book
    have bound : 4*(y+7)≤9*(x+7) := by omega
    have result := chainLe ih bound
    rw [Nat.pow_succ 4 m,Nat.pow_succ 9 m]
    calc
      (4^m*4*8^n)*(y+7) = (4^m*8^n*4)*(y+7) := by ac_rfl
      _ ≤ (9^m*9^n*9)*(Z+7) := result
      _ = (9^m*9*9^n)*(Z+7) := by ac_rfl
  | @mixed x y m n C k word last price ih =>
    have book : 8*y=9*x+k := last.book
    have bound : 8*(y+7)≤9*(x+7) := by omega
    have result := chainLe ih bound
    rw [Nat.pow_succ 8 n,Nat.pow_succ 9 n]
    simpa only [Nat.mul_assoc] using result

private theorem shiftA {W U q : Nat}
    (word : Segment W U (2*q) (3*q) (5*(9^q-8^q))) : 8^q*(U+5)=9^q*(W+5) := by
  have book := word.book
  rw [Nat.pow_mul 2 3 q,Nat.pow_mul 3 2 q] at book
  change 8^q*U=9^q*W+5*(9^q-8^q) at book
  have powLe : 8^q≤9^q := Nat.pow_le_pow_left (by decide) q
  calc
    8^q*(U+5) = 8^q*U+5*8^q := by simp only [Nat.mul_add,Nat.mul_comm 5]
    _ = 9^q*W+5*((9^q-8^q)+8^q) := by rw [book,Nat.mul_add,Nat.add_assoc]
    _ = 9^q*(W+5) := by rw [Nat.sub_add_cancel powLe,Nat.mul_add,Nat.mul_comm 5]

private theorem exitHeight {W U Z q b : Nat}
    (bank : Segment W U (2*q) (3*q) (5*(9^q-8^q)))
    (edge : Segment U Z 2 (1+b) 5) (strong : 3≤b) :
    (16*8^q)*(Z+7)≤(9*9^q)*(W+13) := by
  have power : 16≤2^(1+b) := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : 4≤1+b)
  have cap := Nat.mul_le_mul_right Z power
  rw [edge.book] at cap
  have small : 16*(Z+7)≤9*(U+5)+72 := by omega
  have comparison : 8^q≤9^q := Nat.pow_le_pow_left (by decide) q
  calc
    (16*8^q)*(Z+7) = 8^q*(16*(Z+7)) := by ac_rfl
    _ ≤ 8^q*(9*(U+5)+72) := Nat.mul_le_mul_left _ small
    _ = 9*(8^q*(U+5))+72*8^q := by simp only [Nat.mul_add]; ac_rfl
    _ ≤ 9*(9^q*(W+5))+72*9^q := by
      rw [shiftA bank]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 72 comparison) _
    _ = (9*9^q)*(W+13) := by
      rw [show W+13=(W+5)+8 by omega]
      simp only [Nat.mul_add]
      have constant : 72*9^q=(9*9^q)*8 := by
        calc
          72*9^q = (9*8)*9^q := rfl
          _ = (9*9^q)*8 := by ac_rfl
      rw [constant]
      ac_rfl

private theorem combinedHeight {W U Z X q b m n C : Nat}
    (bank : Segment W U (2*q) (3*q) (5*(9^q-8^q)))
    (edge : Segment U Z 2 (1+b) 5) (strong : 3≤b) (pairs : WeakPairs Z X m n C) :
    (16*4^m*8^(q+n))*(X+7)≤(9*9^m*9^(q+n))*(W+13) := by
  rw [Nat.pow_add 8 q n,Nat.pow_add 9 q n]
  calc
    (16*4^m*(8^q*8^n))*(X+7) = (16*8^q*(4^m*8^n))*(X+7) := by ac_rfl
    _ ≤ (9*9^q*(9^m*9^n))*(W+13) := chainLe (exitHeight bank edge strong) (weakHeight pairs)
    _ = (9*9^m*(9^q*9^n))*(W+13) := by ac_rfl

private theorem padCount {X R m r l : Nat} (enough : r≤2*l)
    (bound : (4^m*8^r)*X≤(9^m*9^r)*R) :
    (4^m*8^(2*l))*X ≤ (9^m*9^(2*l))*R := by
  let k := 2*l-r
  have count : r+k=2*l := by dsimp only [k]; omega
  have eight : 8^r*8^k=8^(2*l) := by rw [←Nat.pow_add,count]
  have nine : 9^r*9^k=9^(2*l) := by rw [←Nat.pow_add,count]
  calc
    (4^m*8^(2*l))*X = ((4^m*8^r)*X)*8^k := by rw [←eight]; ac_rfl
    _ ≤ ((9^m*9^r)*R)*8^k := Nat.mul_le_mul_right _ bound
    _ ≤ ((9^m*9^r)*R)*9^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) k)
    _ = (9^m*9^(2*l))*R := by rw [←nine]; ac_rfl

private theorem paidPowers (m l : Nat) :
    (3^(3*m+l)*9^m)*9^(2*l) ≤ (4^(3*m+l)*4^m)*8^(2*l) := by
  have a : (9:Nat)^m=3^(2*m) := by rw [Nat.pow_mul 3 2 m]
  have b : (9:Nat)^(2*l)=3^(4*l) := by rw [show 4*l=2*(2*l) by omega,Nat.pow_mul 3 2 (2*l)]
  have c : (8:Nat)^(2*l)=4^(3*l) := by rw [Nat.pow_mul 8 2 l,Nat.pow_mul 4 3 l]
  have lo : (3^(3*m+l)*9^m)*9^(2*l) = 243^(m+l) := by
    rw [a,b,←Nat.pow_add,←Nat.pow_add,show (243:Nat)=3^5 by decide,←Nat.pow_mul]
    congr 1 <;> omega
  have hi : (4^(3*m+l)*4^m)*8^(2*l) = 256^(m+l) := by
    rw [c,←Nat.pow_add,←Nat.pow_add,show (256:Nat)=4^4 by decide,←Nat.pow_mul]
    congr 1 <;> omega
  rw [lo,hi]
  exact Nat.pow_le_pow_left (by decide) _

private theorem repayHeight {X R m r l : Nat} (enough : r≤2*l)
    (bound : (4^m*8^r)*X ≤ (9^m*9^r)*R) :
    3^(3*m+l)*X ≤ 4^(3*m+l)*R := by
  have pad := padCount enough bound
  let f := (4:Nat)^m*8^(2*l)
  have scaled : f*(3^(3*m+l)*X) ≤ f*(4^(3*m+l)*R) := by
    calc
      f*(3^(3*m+l)*X) = 3^(3*m+l)*((4^m*8^(2*l))*X) := by dsimp only [f]; ac_rfl
      _ ≤ 3^(3*m+l)*((9^m*9^(2*l))*R) := Nat.mul_le_mul_left _ pad
      _ = ((3^(3*m+l)*9^m)*9^(2*l))*R := by ac_rfl
      _ ≤ ((4^(3*m+l)*4^m)*8^(2*l))*R := Nat.mul_le_mul_right _ (paidPowers m l)
      _ = f*(4^(3*m+l)*R) := by dsimp only [f]; ac_rfl
  exact Nat.le_of_mul_le_mul_left scaled (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

private theorem marginHeight {X Q k e F R : Nat}
    (paid : F*(3^k*(X+7))≤4^k*R)
    (book : 4^(k+e)*Q=3^(k+e)*X+(4^(k+e)-3^(k+e))) :
    (F*4^e)*Q≤3^e*R+F*4^e := by
  have upper : 4^(k+e)*Q≤3^(k+e)*(X+7)+4^(k+e) := by
    rw [book, Nat.mul_add]
    have sub : 4^(k+e)-3^(k+e)≤4^(k+e) := Nat.sub_le _ _
    omega
  have comparison : 4^k*((F*4^e)*Q)≤4^k*(3^e*R+F*4^e) := by
    calc
      4^k*((F*4^e)*Q) = F*(4^(k+e)*Q) := by rw [Nat.pow_add]; ac_rfl
      _ ≤ F*(3^(k+e)*(X+7)+4^(k+e)) := Nat.mul_le_mul_left _ upper
      _ = 3^e*(F*(3^k*(X+7)))+(F*4^(k+e)) := by
        simp only [Nat.mul_add,Nat.pow_add]; ac_rfl
      _ ≤ 3^e*(4^k*R)+(F*4^(k+e)) := Nat.add_le_add_right (Nat.mul_le_mul_left _ paid) _
      _ = 4^k*(3^e*R+F*4^e) := by simp only [Nat.mul_add,Nat.pow_add]; ac_rfl
  exact Nat.le_of_mul_le_mul_left comparison (Nat.pow_pos (by decide))

/-- Main price bound after a physical prefix of the observed dose run. -/
theorem adaptiveHeight {W U Z X q b m n C l e : Nat}
    (bank : Segment W U (2*q) (3*q) (5*(9^q-8^q)))
    (edge : Segment U Z 2 (1+b) 5) (strong : 3≤b) (pairs : WeakPairs Z X m n C)
    (credit : q+n≤2*l) (run : Twos X (3*m+l+e)) :
    (16*4^e)*orbit X (3*m+l+e)≤(9*3^e)*(W+13)+16*4^e := by
  have height := combinedHeight bank edge strong pairs
  have scaled : (4^m*8^(q+n))*(16*(X+7)) ≤ (9^m*9^(q+n))*(9*(W+13)) := by
    calc
      _ = (16*4^m*8^(q+n))*(X+7) := by ac_rfl
      _ ≤ (9*9^m*9^(q+n))*(W+13) := height
      _ = _ := by ac_rfl
  have paid : 16*(3^(3*m+l)*(X+7)) ≤ 4^(3*m+l)*(9*(W+13)) := by
    calc
      _ = 3^(3*m+l)*(16*(X+7)) := by ac_rfl
      _ ≤ _ := repayHeight credit scaled
  have book := A2LongDosePhysicalWordBridge.twos_ledger_of_word run
  rw [TwosCompression.power_conversion] at book
  calc
    _ ≤ 3^e*(9*(W+13))+16*4^e := marginHeight paid book
    _ = _ := by ac_rfl

private theorem twiceWidth {Q W N : Nat} (large : 32≤N) (high : W<15*N)
    (bound : (16*4^2)*Q≤(9*3^2)*(W+13)+16*4^2) : Q<5*N := by
  change 256*Q≤81*(W+13)+256 at bound
  omega

private theorem eightPrice {Q W N : Nat} (large : 32≤N) (high : W<15*N)
    (bound : (16*4^8)*Q≤(9*3^8)*(W+13)+16*4^8) : Q<N := by
  change 1048576*Q≤59049*(W+13)+1048576 at bound
  omega

private theorem finalPhase {X d : Nat} (positive : 1≤d) (run : Twos X d) :
    orbit X d%3=1 := by
  have last := run (d-1) (by omega)
  rw [show d-1+1=d by omega] at last
  omega

/-- The extra two doses suffice for a physical consumer, with no chosen
    terminal valuation. The proof books every return from the same N. -/
theorem reenter {N Y W U Z X q b m n C l j S B : Nat}
    (large : 32≤N) (yLow : 15*N<2*Y) (yHigh : Y<8*N) (high : W<15*N)
    (origin : Segment N W j S B) (bank : Segment W U (2*q) (3*q) (5*(9^q-8^q)))
    (edge : Segment U Z 2 (1+b) 5) (strong : 3≤b) (pairs : WeakPairs Z X m n C)
    (xp : 0<X) (odd : X%2=1) (credit : q+n≤2*l) (run : Twos X (3*m+l+2)) : Progress N Y := by
  have upper := adaptiveHeight bank edge strong pairs credit run
  have pay := twiceWidth large high upper
  have history := compose (compose (compose (compose origin bank) edge) (weakBook pairs))
    (A2LongDosePhysicalWordBridge.twos_segment_of_word xp odd run)
  have positive : 1≤3*m+l+2 := by omega
  exact consumePhaseOne large yLow yHigh pay (orbit_pos X xp _) (orbit_odd X odd _)
    (finalPhase positive run) history

/-- Eight doses of margin yield direct descent during the run itself. -/
theorem descend {N W U Z X q b m n C l j S B : Nat}
    (large : 32≤N) (high : W<15*N) (origin : Segment N W j S B)
    (bank : Segment W U (2*q) (3*q) (5*(9^q-8^q)))
    (edge : Segment U Z 2 (1+b) 5) (strong : 3≤b) (pairs : WeakPairs Z X m n C)
    (xp : 0<X) (odd : X%2=1) (credit : q+n≤2*l) (run : Twos X (3*m+l+8)) :
    A2CertifiedLanding.Descended N := by
  have upper := adaptiveHeight bank edge strong pairs credit run
  have pay := eightPrice large high upper
  have history := compose (compose (compose (compose origin bank) edge) (weakBook pairs))
    (A2LongDosePhysicalWordBridge.twos_segment_of_word xp odd run)
  exact ⟨_,_,_,_,orbit_pos X xp _,orbit_odd X odd _,pay,history⟩

/-- The debt rule also accepts a weak prefix directly from W, including
    bank changes with no preceding (1,b) exit. -/
theorem weakOnlyHeight {W X m n C l e : Nat} (pairs : WeakPairs W X m n C)
    (credit : n≤2*l) (run : Twos X (3*m+l+e)) :
    4^e*orbit X (3*m+l+e)≤3^e*(W+7)+4^e := by
  have paid : 1*(3^(3*m+l)*(X+7)) ≤ 4^(3*m+l)*(W+7) := by
    simpa only [Nat.one_mul] using repayHeight credit (weakHeight pairs)
  have book := A2LongDosePhysicalWordBridge.twos_ledger_of_word run
  rw [TwosCompression.power_conversion] at book
  simpa only [Nat.one_mul] using marginHeight paid book

/-- With no initial exit, the same count needs four extra doses. -/
theorem weakOnlyReenter {N Y W X m n C l j S B : Nat}
    (large : 32≤N) (yLow : 15*N<2*Y) (yHigh : Y<8*N) (high : W<15*N)
    (origin : Segment N W j S B) (pairs : WeakPairs W X m n C)
    (xp : 0<X) (odd : X%2=1) (credit : n≤2*l) (run : Twos X (3*m+l+4)) : Progress N Y := by
  have bound := weakOnlyHeight pairs credit run
  change 256*orbit X (3*m+l+4)≤81*(W+7)+256 at bound
  have pay : orbit X (3*m+l+4)<5*N := by
    clear yLow yHigh origin pairs xp odd credit run
    omega
  have history := compose (compose origin (weakBook pairs))
    (A2LongDosePhysicalWordBridge.twos_segment_of_word xp odd run)
  have positive : 1≤3*m+l+4 := by omega
  exact consumePhaseOne large yLow yHigh pay (orbit_pos X xp _) (orbit_odd X odd _)
    (finalPhase positive run) history

/-- With no initial exit, ten extra doses pay by direct descent. -/
theorem weakOnlyDescend {N W X m n C l j S B : Nat}
    (large : 32≤N) (high : W<15*N) (origin : Segment N W j S B)
    (pairs : WeakPairs W X m n C) (xp : 0<X) (odd : X%2=1)
    (credit : n≤2*l) (run : Twos X (3*m+l+10)) : A2CertifiedLanding.Descended N := by
  have bound := weakOnlyHeight pairs credit run
  change 1048576*orbit X (3*m+l+10)≤59049*(W+7)+1048576 at bound
  have pay : orbit X (3*m+l+10)<N := by
    clear origin pairs xp odd credit run
    omega
  have history := compose (compose origin (weakBook pairs))
    (A2LongDosePhysicalWordBridge.twos_segment_of_word xp odd run)
  exact ⟨_,_,_,_,orbit_pos X xp _,orbit_odd X odd _,pay,history⟩

/-- A chronological prefix of weak pairs and individual doses. Each dose
    starts above the original N; a failed check already gives descent. -/
inductive ChargedPrefix (N start : Nat) : Nat → Nat → Nat → Nat → Nat → Prop where
  | nil : ChargedPrefix N start start 0 0 0 0
  | weak {x y m n d B a b C : Nat} :
      ChargedPrefix N start x m n d B → WeakPairs x y a b C →
        ChargedPrefix N start y (m+a) (n+b) d
          (3^(2*(a+b))*B+2^(2*m+3*n+2*d)*C)
  | two {x y m n d B : Nat} :
      ChargedPrefix N start x m n d B → N≤x → Segment x y 1 2 1 →
        ChargedPrefix N start y m n (d+1) (3*B+2^(2*m+3*n+2*d))

theorem chargedBook {N W X m n d B : Nat} (physical : ChargedPrefix N W X m n d B) :
    Segment W X (2*(m+n)+d) (2*m+3*n+2*d) B := by
  induction physical with
  | nil => exact ⟨A2Header.Physical.refl _, by simp⟩
  | @weak x y m n d B a b C _ word ih =>
    have r : 2*(m+n)+d+2*(a+b)=2*(m+a+(n+b))+d := by omega
    have s : 2*m+3*n+2*d+(2*a+3*b)=2*(m+a)+3*(n+b)+2*d := by omega
    simpa only [r,s] using compose ih (weakBook word)
  | @two x y m n d B _ _ dose ih =>
    have r : 2*(m+n)+d+1=2*(m+n)+(d+1) := by omega
    have s : 2*m+3*n+2*d+2=2*m+3*n+2*(d+1) := by omega
    simpa only [r,s,Nat.pow_one,Nat.mul_one] using compose ih dose

private theorem doseCharge {N X Y : Nat} (large : 505≤N) (above : N≤X)
    (book : 4*Y=3*X+1) : 256*(Y+7)≤193*(X+7) := by omega

/-- The debt counts all paid doses in the ordered physical prefix. -/
theorem chargedHeight {N W X m n d B : Nat} (large : 505≤N)
    (physical : ChargedPrefix N W X m n d B) :
    ((4^m*8^n)*256^d)*(X+7)≤((9^m*9^n)*193^d)*(W+7) := by
  induction physical with
  | nil => simp
  | @weak x y m n d B a b C _ word ih =>
    rw [Nat.pow_add 4 m a,Nat.pow_add 8 n b,Nat.pow_add 9 m a,Nat.pow_add 9 n b]
    calc
      _ = (((4^m*8^n)*256^d)*(4^a*8^b))*(y+7) := by ac_rfl
      _ ≤ (((9^m*9^n)*193^d)*(9^a*9^b))*(W+7) := chainLe ih (weakHeight word)
      _ = _ := by ac_rfl
  | @two x y m n d B _ above dose ih =>
    have book : 4*y=3*x+1 := dose.book
    rw [Nat.pow_succ 256 d,Nat.pow_succ 193 d]
    simpa only [Nat.mul_assoc] using chainLe ih (doseCharge large above book)

private theorem chargedPowers (m l : Nat) :
    (193^(3*m+l)*9^m)*9^(2*l) ≤ (256^(3*m+l)*4^m)*8^(2*l) := by
  have left : (193^(3*m+l)*9^m)*9^(2*l)=(193^3*9)^m*(193*9^2)^l := by
    rw [Nat.pow_add 193 (3*m) l,Nat.pow_mul 193 3 m,Nat.pow_mul 9 2 l]
    simp only [Nat.mul_pow]; ac_rfl
  have right : (256^(3*m+l)*4^m)*8^(2*l)=(256^3*4)^m*(256*8^2)^l := by
    rw [Nat.pow_add 256 (3*m) l,Nat.pow_mul 256 3 m,Nat.pow_mul 8 2 l]
    simp only [Nat.mul_pow]; ac_rfl
  rw [left,right]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) m) (Nat.pow_le_pow_left (by decide) l)

/-- An exact surplus cut, with the adjoined margin `e` still visible. -/
theorem chargedMargin {N W X m n l e B : Nat} (large : 505≤N) (credit : n≤2*l)
    (physical : ChargedPrefix N W X m n (3*m+l+e) B) : 256^e*(X+7)≤193^e*(W+7) := by
  have h := chargedHeight large physical
  have scaled : (4^m*8^n)*(256^(3*m+l+e)*(X+7)) ≤
      (9^m*9^n)*(193^(3*m+l+e)*(W+7)) := by simpa only [Nat.mul_assoc] using h
  have pad := padCount credit scaled
  let f := (256:Nat)^(3*m+l)*4^m*8^(2*l)
  have comparison : f*(256^e*(X+7))≤f*(193^e*(W+7)) := by
    calc
      _ = (4^m*8^(2*l))*(256^(3*m+l+e)*(X+7)) := by
        rw [Nat.pow_add]; dsimp only [f]; ac_rfl
      _ ≤ (9^m*9^(2*l))*(193^(3*m+l+e)*(W+7)) := pad
      _ = ((193^(3*m+l)*9^m)*9^(2*l))*(193^e*(W+7)) := by rw [Nat.pow_add]; ac_rfl
      _ ≤ ((256^(3*m+l)*4^m)*8^(2*l))*(193^e*(W+7)) :=
        Nat.mul_le_mul_right _ (chargedPowers m l)
      _ = _ := rfl
  have fp : 0<f := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    (Nat.pow_pos (by decide))
  exact Nat.le_of_mul_le_mul_left comparison fp

private theorem chargedFour {N W X : Nat} (high : W<15*N)
    (bound : 256^4*(X+7)≤193^4*(W+7)) : X<5*N := by
  change 4294967296*(X+7)≤1387488001*(W+7) at bound
  omega

private theorem chargedTen {N W X : Nat} (high : W<15*N)
    (bound : 256^10*(X+7)≤193^10*(W+7)) : X<N := by
  simp only [Nat.reducePow] at bound
  omega

/-- At the first four-dose surplus the last block is a dose, giving the
    phase used below. The type records the physical history at the cut. -/
theorem signedReenter {N Y W X m n l j S B C : Nat} (large : 505≤N)
    (yLow : 15*N<2*Y) (yHigh : Y<8*N) (high : W<15*N) (wp : 0<W) (wo : W%2=1)
    (origin : Segment N W j S B) (phase : X%3=1) (credit : n≤2*l)
    (physical : ChargedPrefix N W X m n (3*m+l+4) C) : Progress N Y := by
  have run := chargedBook physical
  have bits : 0<X ∧ X%2=1 := by
    rw [←A2Header.physical_endpoint run.physical]
    exact ⟨orbit_pos W wp _,orbit_odd W wo _⟩
  have width := chargedFour high (chargedMargin large credit physical)
  exact consumePhaseOne (by omega) yLow yHigh width bits.1 bits.2 phase (compose origin run)

/-- Ten doses of excess pay even if every earlier dose was separated by
    more weak pairs. No final valuation or final residue is required. -/
theorem signedDescend {N W X m n l j S B C : Nat} (large : 505≤N)
    (high : W<15*N) (wp : 0<W) (wo : W%2=1) (origin : Segment N W j S B)
    (credit : n≤2*l) (physical : ChargedPrefix N W X m n (3*m+l+10) C) :
    A2CertifiedLanding.Descended N := by
  have run := chargedBook physical
  have bits : 0<X ∧ X%2=1 := by
    rw [←A2Header.physical_endpoint run.physical]
    exact ⟨orbit_pos W wp _,orbit_odd W wo _⟩
  have below := chargedTen high (chargedMargin large credit physical)
  exact ⟨X,_,_,_,bits.1,bits.2,below,compose origin run⟩

/-- Weak pairs cannot increase the signed balance. At the first success,
    the last physical block is a dose, which restores phase one. -/
theorem firstChargedEvent {N W X m n d B e : Nat} (margin : 1≤e)
    (physical : ChargedPrefix N W X m n d B) (enough : 3*m+(n+1)/2+e≤d) :
    ∃ Z a b C, Z%3=1 ∧ ChargedPrefix N W Z a b (3*a+(b+1)/2+e) C := by
  induction physical with
  | nil => omega
  | @weak x y m n d B a b C _ _ ih =>
    have fewer : (n+1)/2≤(n+b+1)/2 := by omega
    exact ih (by omega)
  | @two x y m n d B run above dose ih =>
    by_cases earlier : 3*m+(n+1)/2+e≤d
    · exact ih earlier
    have count : d+1=3*m+(n+1)/2+e := by omega
    have book : 4*y=3*x+1 := dose.book
    have phase : y%3=1 := by omega
    exact ⟨y,m,n,_,phase,count ▸ (ChargedPrefix.two run above dose)⟩

/-- The first crossing of signed credit 8 suffices, even if the currently
    observed prefix ends later at a weak pair. -/
theorem observeCreditEight {N Y W X m n d C j S B : Nat} (large : 505≤N)
    (yLow : 15*N<2*Y) (yHigh : Y<8*N) (high : W<15*N) (wp : 0<W) (wo : W%2=1)
    (origin : Segment N W j S B) (physical : ChargedPrefix N W X m n d C)
    (enough : 3*m+(n+1)/2+4≤d) : Progress N Y := by
  obtain ⟨Z,a,b,c,phase,first⟩ := firstChargedEvent (by decide : 1≤4) physical enough
  have credit : b≤2*((b+1)/2) := by omega
  exact signedReenter large yLow yHigh high wp wo origin phase credit first

/-- The first crossing of signed credit 20 has already descended. -/
theorem observeCreditTwenty {N W X m n d C j S B : Nat} (large : 505≤N)
    (high : W<15*N) (wp : 0<W) (wo : W%2=1) (origin : Segment N W j S B)
    (physical : ChargedPrefix N W X m n d C) (enough : 3*m+(n+1)/2+10≤d) :
    A2CertifiedLanding.Descended N := by
  obtain ⟨Z,a,b,c,_,first⟩ := firstChargedEvent (by decide : 1≤10) physical enough
  have credit : b≤2*((b+1)/2) := by omega
  exact signedDescend large high wp wo origin credit first

/-- The signed balance depends only on the two physical clocks. -/
theorem clockBalance (m n d : Nat) :
    5*(2*m+3*n+2*d)+6*m+n = 8*(2*(m+n)+d)+2*d := by omega

/-- Read the threshold directly from the returns and binary divisions. -/
theorem observeClockEight {N Y W X m n d C j S B : Nat} (large : 505≤N)
    (yLow : 15*N<2*Y) (yHigh : Y<8*N) (high : W<15*N) (wp : 0<W) (wo : W%2=1)
    (origin : Segment N W j S B) (physical : ChargedPrefix N W X m n d C)
    (enough : 8*(2*(m+n)+d)+8 ≤ 5*(2*m+3*n+2*d)) : Progress N Y := by
  have threshold : 3*m+(n+1)/2+4≤d := by omega
  exact observeCreditEight large yLow yHigh high wp wo origin physical threshold

/-- A twenty-unit clock margin yields a descent at a booked physical cut. -/
theorem observeClockTwenty {N W X m n d C j S B : Nat} (large : 505≤N)
    (high : W<15*N) (wp : 0<W) (wo : W%2=1) (origin : Segment N W j S B)
    (physical : ChargedPrefix N W X m n d C)
    (enough : 8*(2*(m+n)+d)+20 ≤ 5*(2*m+3*n+2*d)) : A2CertifiedLanding.Descended N := by
  have threshold : 3*m+(n+1)/2+10≤d := by omega
  exact observeCreditTwenty large high wp wo origin physical threshold

end CollatzCharacterBridge.Front4bAdaptiveRecharge
