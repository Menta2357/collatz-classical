import Base65K2Adaptive

namespace Base65SlopeSync

open Base0Length32 TerrasClock

/-- Two physical words of the same length synchronize their slopes when the
    initially larger slope is (3^p) times the other and its word has (p)
    fewer odd steps. The additive of each physical word is preserved. -/
theorem alignBooks {x y l r a b p c d : Nat}
    (left : Book x l a a c) (right : Book y r a b d)
    (balance : b+p=a) (q : Nat) :
    Book (x+2^a*q) (l+3^a*q) a a c ∧
      Book (y+2^a*(3^p*q)) (r+3^a*q) a b d := by
  have gain : 3^b*(3^p*q)=3^a*q := by
    rw [←Nat.mul_assoc,←Nat.pow_add,balance]
  refine ⟨Base65K2.liftBook left q,?_⟩
  rw [←gain]
  exact Base65K2.liftBook right (3^p*q)

/-- Once the slopes agree, lift an exact encounter of the representatives at
    a common step length and odd count. -/
theorem joinLift {x y z a b c d : Nat}
    (left : Book x z a b c) (right : Book y z a b d) (q : Nat) :
    Book (x+2^a*q) (z+3^b*q) a b c ∧
      Book (y+2^a*q) (z+3^b*q) a b d :=
  ⟨Base65K2.liftBook left q, Base65K2.liftBook right q⟩

/-- For the pair (X,27X-5), the two words are OOO and EEE. -/
theorem cogenticAlign (q : Nat) :
    Book (7+8*q) (26+27*q) 3 3 19 ∧
      Book (184+216*q) (23+27*q) 3 0 0 := by
  have left : Book 7 26 3 3 19 := by unfold Book; decide
  have right : Book 184 23 3 0 0 := by unfold Book; decide
  simpa only [Nat.reducePow,Nat.reduceMul,←Nat.mul_assoc] using
    alignBooks (p:=3) left right (by decide) q

theorem cogenticJoin (q : Nat) :
    Book (13+64*q) (2+9*q) 6 2 11 ∧
      Book (10+64*q) (2+9*q) 6 2 38 := by
  have left : Book 13 2 6 2 11 := by unfold Book; decide
  have right : Book 10 2 6 2 38 := by unfold Book; decide
  simpa only [Nat.reducePow] using joinLift left right q

/-- For the pair (X,3^8X-5), Principia balances 13 odd steps with five.
    Its aligned outputs differ by 193. -/
theorem principiaAlign (q : Nat) :
    Book (8191+8192*q) (1594322+1594323*q) 13 13 1586131 ∧
      Book (53741146+53747712*q) (1594129+1594323*q) 13 5 6290 := by
  have left : Book 8191 1594322 13 13 1586131 := by unfold Book; decide
  have right : Book 53741146 1594129 13 5 6290 := by unfold Book; decide
  simpa only [Nat.reducePow,Nat.reduceMul,←Nat.mul_assoc] using
    alignBooks (p:=8) left right (by decide) q

theorem principiaJoin (q : Nat) :
    Book (2577+4096*q) (17+27*q) 12 3 53 ∧
      Book (2384+4096*q) (17+27*q) 12 3 5264 := by
  have left : Book 2577 17 12 3 53 := by unfold Book; decide
  have right : Book 2384 17 12 3 5264 := by unfold Book; decide
  simpa only [Nat.reducePow] using joinLift left right q

end Base65SlopeSync

namespace CogenticBase65P2

open CollatzCharacterBridge.CoberturaInverted
open Base0Length32 Base0PhaseTwoMinimum Base0Base65Minimum Base65K2 Base65K2Adaptive TerrasClock

def parameter (h : Nat) : Nat := 2269+32768*h
def lowerCut (h : Nat) : Nat := 370852316239+5355700839936*h
def upperCut (h : Nat) : Nat := 10013012538448+144603922678272*h
def meeting (h : Nat) : Nat := 176009986028+2541865828329*h

private def bank (h : Nat) : Nat := 46356539529+669462604992*h
private def connector (h : Nat) : Nat := 19556665114+282429536481*h

private theorem compose {x y z p q a b c d : Nat}
    (first : Book x y p a c) (last : Book y z q b d) :
    Book x z (p+q) (a+b) (3^b*c+2^p*d) := by
  refine ⟨?_,?_,?_⟩
  · rw [orbit_add,first.1,last.1]
  · rw [oddCount_add,first.1,first.2.1,last.2.1]
  · rw [additive_add,first.1,first.2.2,last.2.1,last.2.2]

theorem source_is_historical (h : Nat) :
    Y (sourceIndex (parameter h))=2*(cut (parameter h)-1) := by
  unfold Y sourceIndex cut
  omega

theorem source_rank_one (h : Nat) : (sourceIndex (parameter h)+2)%8=6 := by
  change (336872+516560652*(2269+32768*h)+2)%8=6
  have eq : 336872+516560652*(2269+32768*h)+2 =
      8*(146509557032+2115832430592*h)+6 := by omega
  rw [eq,Nat.mul_add_mod]

theorem cut_translation (h : Nat) : upperCut h+5=27*lowerCut h := by
  unfold lowerCut upperCut
  omega

/-- The two original routes up to the input of the synchronizing words. -/
theorem historical_prefixes (h : Nat) :
    Book (Y (sourceIndex (parameter h))) (lowerCut h) 8 1 64 ∧
      Book (Y (originalIndex (parameter h))) (upperCut h) 24 14 47024932 := by
  have source : Y (sourceIndex (parameter h)) =
      31646064319040+2^8*(1785233613312*h) := by
    unfold Y sourceIndex parameter
    simp only [Nat.reducePow]
    omega
  have origin : Y (originalIndex (parameter h)) =
      35122634950844+2^24*(30233088*h) := by
    rw [inputValue]
    unfold parameter
    simp only [Nat.reducePow]
    omega
  constructor
  · have base : Book 31646064319040 370852316239 8 1 64 := by unfold Book; decide
    rw [source,lowerCut]
    simpa only [Nat.reducePow,Nat.reduceMul,←Nat.mul_assoc] using liftBook base (1785233613312*h)
  · have base : Book 35122634950844 10013012538448 24 14 47024932 := by unfold Book; decide
    rw [origin,upperCut]
    simpa only [Nat.reducePow,Nat.reduceMul,←Nat.mul_assoc] using liftBook base (30233088*h)

theorem connector_books (h : Nat) :
    Book (lowerCut h) (meeting h) 9 5 259 ∧
      Book (upperCut h) (meeting h) 9 2 304 := by
  have low : 7+8*bank h=lowerCut h := by unfold bank lowerCut; omega
  have high : 184+216*bank h=upperCut h := by unfold bank upperCut; omega
  have alignL : 26+27*bank h=13+64*connector h := by unfold bank connector; omega
  have alignR : 23+27*bank h=10+64*connector h := by unfold bank connector; omega
  have last : 2+9*connector h=meeting h := by unfold connector meeting; omega
  obtain ⟨left,right⟩ := Base65SlopeSync.cogenticAlign (bank h)
  obtain ⟨leftFinal,rightFinal⟩ := Base65SlopeSync.cogenticJoin (connector h)
  rw [low,alignL] at left
  rw [high,alignR] at right
  rw [last] at leftFinal rightFinal
  constructor
  · simpa only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] using compose left leftFinal
  · simpa only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] using compose right rightFinal

theorem shared_books (h : Nat) :
    Book (Y (originalIndex (parameter h))) (meeting h) 33 16 5523498052 ∧
      Book (Y (sourceIndex (parameter h))) (meeting h) 17 6 81856 := by
  obtain ⟨m,y⟩ := historical_prefixes h
  obtain ⟨mEnd,yEnd⟩ := connector_books h
  constructor
  · simpa only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] using compose y yEnd
  · simpa only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] using compose m mEnd

theorem convergence_under_smaller (h : Nat)
    (smaller : SmallerLabels (originalIndex (parameter h))) :
    Converges (Y (originalIndex (parameter h))) := by
  obtain ⟨origin,source⟩ := shared_books h
  obtain ⟨rank,price⟩ := sourcePrice (parameter h)
  exact sharedReduction origin source rank price smaller

theorem convergence_of_mod (t : Nat) (phase : t%32768=2269)
    (smaller : SmallerLabels (originalIndex t)) : Converges (Y (originalIndex t)) := by
  have eq : t=parameter (t/32768) := by unfold parameter; omega
  rw [eq] at smaller ⊢
  exact convergence_under_smaller _ smaller

end CogenticBase65P2
