import CoberturaD2Composition

namespace CollatzCharacterBridge.CoberturaD2FiniteChain

open CoberturaInverted (X Y Converges Transfer cylinder converges_shift)
open CoberturaD2Composition (PhysicalBook)

/-- A chain runs from an obligation to an endpoint that can settle it.
    Physical moves use two books with a common endpoint. A P move goes
    from Y to X in the chain, so it uses the implication from X to Y. -/
inductive Chain : Nat → Nat → Prop where
  | done (n : Nat) : Chain n n
  | physical {n next cut terminal nSteps nOdds nCost nextSteps nextOdds nextCost : Nat} :
      PhysicalBook n cut nSteps nOdds nCost →
      PhysicalBook next cut nextSteps nextOdds nextCost →
      Chain next terminal → Chain n terminal
  | transfer {terminal : Nat} (k : Nat) :
      Chain (X (3*k+1)) terminal → Chain (Y (3*k+1)) terminal

private theorem from_meeting {n next cut nSteps nOdds nCost nextSteps nextOdds nextCost : Nat}
    (fromOrigin : PhysicalBook n cut nSteps nOdds nCost)
    (fromNext : PhysicalBook next cut nextSteps nextOdds nextCost)
    (atNext : Converges next) : Converges n := by
  have atCut := (converges_shift next nextSteps).mpr atNext
  rw [fromNext.1, ←fromOrigin.1] at atCut
  exact (converges_shift n nSteps).mp atCut

theorem Chain.transport {n terminal : Nat} (route : Chain n terminal)
    (restOne : ∀ k, Transfer (3*k+1)) : Converges terminal → Converges n := by
  induction route with
  | done _ => exact id
  | physical fromOrigin fromNext _ ih =>
    exact fun atEnd => from_meeting fromOrigin fromNext (ih atEnd)
  | transfer k _ ih =>
    exact fun atEnd => restOne k (ih atEnd)

theorem Chain.exclude_minimal {n terminal : Nat} (route : Chain n terminal)
    (restOne : ∀ k, Transfer (3*k+1)) (positive : 0 < terminal) (price : terminal < n)
    (smaller : ∀ w, 0 < w → w < n → Converges w) : Converges n :=
  route.transport restOne (smaller terminal positive price)

private theorem lift_book {base finish steps odds cost : Nat}
    (book : PhysicalBook base finish steps odds cost) (q : Nat) :
    PhysicalBook (base + 2^steps*q) (finish + 3^odds*q) steps odds cost := by
  obtain ⟨hit, count, charge⟩ := cylinder base steps q
  rw [book.1, book.2.1] at hit
  exact ⟨hit, count.trans book.2.1, charge.trans book.2.2⟩

namespace Row151

def origin (h : Nat) : Nat := 151 + 20736*h
def firstIndex (h : Nat) : Nat := 359 + 49152*h
def secondIndex (h : Nat) : Nat := 4322 + 589824*h
def thirdIndex (h : Nat) : Nat := 5763 + 786432*h
def firstMeeting (h : Nat) : Nat := 512 + 69984*h
def secondMeeting (h : Nat) : Nat := 4616 + 629856*h
def thirdMeeting (h : Nat) : Nat := 36929 + 5038848*h
def terminal (h : Nat) : Nat := 76 + 10368*h

/-- Each block between P moves is certified by a pair of forward books.
    Five final even steps extend the tabulated endpoint 16(n+1) to (n+1)/2. -/
theorem physical_books (h : Nat) :
    PhysicalBook (origin h) (firstMeeting h) 3 3 19 ∧
    PhysicalBook (Y (3*firstIndex h+1)) (firstMeeting h) 9 2 10 ∧
    PhysicalBook (X (3*firstIndex h+1)) (secondMeeting h) 9 6 4348 ∧
    PhysicalBook (Y (3*secondIndex h+1)) (secondMeeting h) 11 3 85 ∧
    PhysicalBook (X (3*secondIndex h+1)) (thirdMeeting h) 8 5 395 ∧
    PhysicalBook (Y (3*thirdIndex h+1)) (thirdMeeting h) 10 4 446 ∧
    PhysicalBook (X (3*thirdIndex h+1)) (terminal h) 11 1 32 := by
  have y1 : Y (3*firstIndex h+1) = 29126 + 3981312*h := by
    simp only [Y, firstIndex]
    omega
  have x1 : X (3*firstIndex h+1) = 3236 + 442368*h := by
    simp only [X, firstIndex]
    omega
  have y2 : Y (3*secondIndex h+1) = 350129 + 47775744*h := by
    simp only [Y, secondIndex]
    omega
  have x2 : X (3*secondIndex h+1) = 38903 + 5308416*h := by
    simp only [X, secondIndex]
    omega
  have y3 : Y (3*thirdIndex h+1) = 466850 + 63700992*h := by
    simp only [Y, thirdIndex]
    omega
  have x3 : X (3*thirdIndex h+1) = 51872 + 7077888*h := by
    simp only [X, thirdIndex]
    omega
  rw [y1, x1, y2, x2, y3, x3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [origin, firstMeeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul] using
      lift_book (show PhysicalBook 151 512 3 3 19 by decide) (2592*h)
  · simpa only [firstMeeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul] using
      lift_book (show PhysicalBook 29126 512 9 2 10 by decide) (7776*h)
  · simpa only [secondMeeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul] using
      lift_book (show PhysicalBook 3236 4616 9 6 4348 by decide) (864*h)
  · simpa only [secondMeeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul] using
      lift_book (show PhysicalBook 350129 4616 11 3 85 by decide) (23328*h)
  · simpa only [thirdMeeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul] using
      lift_book (show PhysicalBook 38903 36929 8 5 395 by decide) (20736*h)
  · simpa only [thirdMeeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul] using
      lift_book (show PhysicalBook 466850 36929 10 4 446 by decide) (62208*h)
  · simpa only [terminal, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul] using
      lift_book (show PhysicalBook 51872 76 11 1 32 by decide) (3456*h)

theorem chain (h : Nat) : Chain (origin h) (terminal h) := by
  obtain ⟨nToA, yToA, xToB, yToB, xToC, yToC, xToEnd⟩ := physical_books h
  have atEnd : PhysicalBook (terminal h) (terminal h) 0 0 0 := ⟨rfl, rfl, rfl⟩
  exact .physical nToA yToA (.transfer (firstIndex h)
    (.physical xToB yToB (.transfer (secondIndex h)
      (.physical xToC yToC (.transfer (thirdIndex h)
        (.physical xToEnd atEnd (.done (terminal h))))))))

theorem endpoint_price (h : Nat) : 0 < terminal h ∧ terminal h < origin h := by
  simp only [origin, terminal]
  omega

theorem exclude_minimal (h : Nat) (restOne : ∀ k, Transfer (3*k+1))
    (smaller : ∀ w, 0 < w → w < origin h → Converges w) : Converges (origin h) := by
  obtain ⟨positive, price⟩ := endpoint_price h
  exact (chain h).exclude_minimal restOne positive price smaller

end Row151
end CollatzCharacterBridge.CoberturaD2FiniteChain
