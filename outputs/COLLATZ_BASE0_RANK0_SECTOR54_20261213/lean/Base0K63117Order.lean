import Base0K63117Neighbors
import CollatzResidualBase0Rank0Phase117

/-! A two-level obligation rank for the 9/63/117 phase, and transport from
    historical X/Y books to the local K/A pairs. -/
namespace Base0K63117Order

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open Base0Direct27 (Book)
open CollatzResidualBase0W768Complete (liftAffine)
open CollatzResidualBase0Rank0Cylinder45 (Excluded)

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def obligationRank (i : Nat) : Nat := if i%54=9 then 1 else 0

/-- Exactly the historical exterior filters up to the H3 removal, followed
    by a strictly smaller obligation rank. -/
def Lower (a : Nat) : Prop :=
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
    obligationRank i < obligationRank a → Transfer i

private theorem outside54 {i : Nat}
    (no1 : ∀ n, i≠Base0Lift1Direct.a1 n)
    (no63 : ¬CollatzResidualBase0Rank0Phase63.Removed i)
    (no117 : ¬CollatzResidualBase0Rank0Phase117.Removed i) : i%54≠9 := by
  intro phase
  let n := i/54
  have form : i=9+54*n := by dsimp [n]; omega
  have parts : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases parts with h | h | h
  · have eq : i=Base0Lift1Direct.a1 (n/3) := by
      unfold Base0Lift1Direct.a1
      omega
    exact no1 (n/3) eq
  · have eq : i=CollatzResidualBase0Rank0Phase63.a (n/3) := by
      unfold CollatzResidualBase0Rank0Phase63.a
      omega
    exact no63 ⟨n/3,eq⟩
  · have eq : i=CollatzResidualBase0Rank0Phase117.a (n/3) := by
      unfold CollatzResidualBase0Rank0Phase117.a
      omega
    exact no117 ⟨n/3,eq⟩

theorem rankOne (n : Nat) : obligationRank (9+54*n)=1 := by
  have phase : (9+54*n)%54=9 := by omega
  simp [obligationRank, phase]

theorem remainingFromLower (n : Nat) (low : Lower (9+54*n)) :
    CollatzResidualBase0Rank0Phase117.Remaining0 := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 no59 no1 no63 no117
  have phase : i%54≠9 := outside54 no1 no63 no117
  have rankLt : obligationRank i<obligationRank (9+54*n) := by
    rw [rankOne]
    simp [obligationRank, phase]
  exact low i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 rankLt

private theorem fromPath {x j z s B : Nat} {w : String}
    (p : Path x j z s B w) : Book x j z s B :=
  ⟨p.1, p.2.1, p.2.2.1⟩

private theorem composeBook {x y z j k s t B D : Nat}
    (p : Book x j y s B) (q : Book y k z t D) :
    Book x (j+k) z (s+t) (3^t*B+2^j*D) := by
  obtain ⟨hx, hxs, hxB⟩ := p
  obtain ⟨hy, hys, hyB⟩ := q
  exact ⟨by rw [orbit_add, hx, hy], by rw [oddCount_add, hx, hxs, hys],
    by rw [additive_add, hx, hys, hxB, hyB]⟩

theorem bookConv {x y j o B : Nat} (book : Book x j y o B) :
    Converges x ↔ Converges y := by
  have shift := converges_shift x j
  rw [book.1] at shift
  exact shift.symm

/-- Correct-direction transport; the two clocks and additive books may differ. -/
theorem transportBooks {a x y j k o p B C : Nat}
    (pay : Transfer a) (left : Book (X a) j x o B)
    (right : Book (Y a) k y p C) : Converges x → Converges y := by
  intro hx
  exact (bookConv right).mp (pay ((bookConv left).mpr hx))

theorem transferK1Books (n : Nat) (low : Lower (9+54*n))
    {x y j k o p B C : Nat}
    (left : Book (X (9+54*n)) j x o B)
    (right : Book (Y (9+54*n)) k y p C) :
    Converges x → Converges y :=
  transportBooks
    (CollatzResidualBase0Rank0Phase117.transferK1 (remainingFromLower n low) n)
    left right

/-- The historical 63 books give the A implication for either parity of x. -/
theorem historical63ToA (n j : Nat) (low : Lower (9+54*n)) :
    let x := 7748+19683*j
    Converges x → Converges (3*x-4) := by
  dsimp only
  have rem63 := CollatzResidualBase0Rank0Phase117.restore
    (remainingFromLower n low)
  have pay := CollatzResidualBase0Rank0Phase63.transferC rem63 j
  have result := transportBooks pay
    (fromPath (CollatzResidualBase0Rank0Phase63.cX12 j))
    (fromPath (CollatzResidualBase0Rank0Phase63.cY12 j))
  have yEq : 23240+59049*j=3*(7748+19683*j)-4 := by omega
  rw [yEq] at result
  exact result

private theorem original117X (j : Nat) :
    Path (X (CollatzResidualBase0Rank0Phase117.a j)) 1
      (530+729*j) 1 1 "O" := by
  have p : Path 353 1 530 1 1 "O" := by unfold Path; decide +kernel
  rw [show X (CollatzResidualBase0Rank0Phase117.a j)=353+486*j by
    unfold X CollatzResidualBase0Rank0Phase117.a; omega]
  exact liftAffine (z:=243) p (by decide) (by decide) j

private theorem original117Y (j : Nat) :
    Path (Y (CollatzResidualBase0Rank0Phase117.a j)) 1
      (4769+6561*j) 1 1 "O" := by
  have p : Path 3179 1 4769 1 1 "O" := by unfold Path; decide +kernel
  rw [show Y (CollatzResidualBase0Rank0Phase117.a j)=3179+4374*j by
    unfold Y CollatzResidualBase0Rank0Phase117.a; omega]
  exact liftAffine (z:=2187) p (by decide) (by decide) j

/-- Absolute books from the same 117 original through K to its adjacent exit. -/
theorem historical117Books (j n v : Nat)
    (entry : 530+729*j=Base0K63117Neighbors.K n v) :
    let t := Base0K63117Neighbors.T n v
    Book (X (CollatzResidualBase0Rank0Phase117.a j)) (2*n+4)
      (2+t) (n+3)
      (3^(n+2)+2*(3*Base0K63117Neighbors.cycleCost (n+1)+2^(2*(n+1)))) ∧
    Book (Y (CollatzResidualBase0Rank0Phase117.a j)) (2*n+4)
      (1+t) (n+1)
      (3^n+2*(8*Base0K63117Neighbors.cycleCost n)) := by
  dsimp only
  obtain ⟨low, high⟩ := Base0K63117Neighbors.adjacentBooks n v
  have first := original117X j
  have second := original117Y j
  rw [← entry] at low
  have upperEntry : 4769+6561*j=9*Base0K63117Neighbors.K n v-1 := by
    rw [← entry]
    omega
  rw [upperEntry] at second
  have a := composeBook (fromPath first) low
  have b := composeBook (fromPath second) high
  constructor
  · simpa only [show 1+(2*n+3)=2*n+4 by omega,
      show 1+(n+2)=n+3 by omega,
      show (2:Nat)^1=2 by decide, Nat.mul_one] using a
  · simpa only [show 1+(2*n+3)=2*n+4 by omega,
      show 1+n=n+1 by omega,
      show (2:Nat)^1=2 by decide, Nat.mul_one] using b

/-- A phase-one obligation from 117 transports from the neighboring pair
    after the exact original O/O history. -/
theorem historical117Adjacent (j n v : Nat)
    (low : Lower (CollatzResidualBase0Rank0Phase117.a j))
    (entry : 530+729*j=Base0K63117Neighbors.K n v) :
    Converges (2+Base0K63117Neighbors.T n v) →
      Converges (1+Base0K63117Neighbors.T n v) := by
  have aEq : CollatzResidualBase0Rank0Phase117.a j=9+54*(2+3*j) := by
    unfold CollatzResidualBase0Rank0Phase117.a
    omega
  have lower' : Lower (9+54*(2+3*j)) := by rwa [aEq] at low
  obtain ⟨left,right⟩ := historical117Books j n v entry
  rw [aEq] at left right
  exact transferK1Books (2+3*j) lower' left right

/-- A direct odd A exit, separate from the historical 63 transfer. -/
theorem oddAAdjacent (j : Nat) :
    Book (147+256*j) 4 (83+144*j) 2 5 ∧
    Book (3*(147+256*j)-4) 4 (82+144*j) 1 1 := by
  have p : Path 147 4 83 2 5 "OOEE" := by unfold Path; decide +kernel
  have q : Path 437 4 82 1 1 "OEEE" := by unfold Path; decide +kernel
  have left := liftAffine (da:=256) (db:=144) (z:=16) p
    (by decide) (by decide) j
  have right := liftAffine (da:=768) (db:=144) (z:=48) q
    (by decide) (by decide) j
  rw [show 437+768*j=3*(147+256*j)-4 by omega] at right
  exact ⟨fromPath left, fromPath right⟩

theorem oddAMeet (j : Nat) :
    Book (147+256*j) 8 (47+81*j) 4 125 ∧
    Book (3*(147+256*j)-4) 8 (47+81*j) 3 233 := by
  obtain ⟨left,right⟩ := oddAAdjacent j
  have phase : (81+144*j)%16=1 := by omega
  obtain ⟨tailLeft,tailRight⟩ := Base0K63117Neighbors.adjacentMeet phase
  have leftStart : 83+144*j=2+(81+144*j) := by omega
  have rightStart : 82+144*j=1+(81+144*j) := by omega
  have terminal : 2+9*((81+144*j)/16)=47+81*j := by omega
  rw [← leftStart, terminal] at tailLeft
  rw [← rightStart, terminal] at tailRight
  have a := composeBook left tailLeft
  have b := composeBook right tailRight
  constructor
  · simpa only [show 4+4=8 by decide, show 2+2=4 by decide,
      show (3:Nat)^2=9 by decide, show (2:Nat)^4=16 by decide,
      show 9*5+16*5=125 by decide] using a
  · simpa only [show 4+4=8 by decide, show 1+2=3 by decide,
      show (3:Nat)^2=9 by decide, show (2:Nat)^4=16 by decide,
      show 9*1+16*14=233 by decide] using b

end Base0K63117Order
