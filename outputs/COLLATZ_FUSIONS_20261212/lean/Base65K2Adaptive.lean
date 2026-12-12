import Base65K2

namespace Base65K2Adaptive

open CollatzCharacterBridge.CoberturaInverted
open CollatzCharacterBridge.NexoRegionOddRun (oddRun_endpoint)
open Base0Length32 Base0PhaseTwoMinimum Base0Base65Minimum Base65K2 TerrasClock

def cut (t : Nat) : Nat := 4547783+6973568802*t
def sourceIndex (t : Nat) : Nat := 336872+516560652*t

theorem cutBook (t : Nat) : Book (Y (originalIndex t)) (cut t) 17 10 349156 := by
  have base : Book 10094780 4547783 17 10 349156 := by unfold Book; decide
  have start : Y (originalIndex t) = 10094780+2^17*(118098*t) := by
    rw [inputValue]
    simp only [Nat.reducePow]
    omega
  have finish : cut t = 4547783+3^10*(118098*t) := by
    unfold cut
    simp only [Nat.reducePow]
    omega
  rw [start,finish]
  exact liftBook base (118098*t)

theorem sourcePrice (t : Nat) :
    RankAtMostTwo (sourceIndex t) ∧ Y (sourceIndex t) < Y (originalIndex t) := by
  constructor
  · change (336872+516560652*t+2)%8 ≠ 0
    rw [show 336872+516560652*t+2=8*(42109+64570081*t)+(2+4*t) by omega,
      Nat.mul_add_mod]
    omega
  · rw [inputValue]
    unfold Y sourceIndex
    omega

private theorem compose {x y z p q a b c d : Nat}
    (first : Book x y p a c) (last : Book y z q b d) :
    Book x z (p+q) (a+b) (3^b*c+2^p*d) := by
  refine ⟨?_,?_,?_⟩
  · rw [orbit_add,first.1,last.1]
  · rw [oddCount_add,first.1,first.2.1,last.2.1]
  · rw [additive_add,first.1,first.2.2,last.2.1,last.2.2]

private theorem runCount {x a b : Nat} (entry : x+1=2^a*b) : oddCount x a=a := by
  induction a generalizing x b with
  | zero => rfl
  | succ a ih =>
    have twice : x+1=2*(2^a*b) := by rw [entry,Nat.pow_succ]; ac_rfl
    have odd : x%2=1 := by omega
    have first := shortcut_odd odd
    have next : shortcut x+1=2^a*(3*b) := by
      rw [show 2^a*(3*b)=3*(2^a*b) by ac_rfl]
      omega
    rw [show a+1=1+a by omega,oddCount_add]
    have one : oddCount x 1=1 := by simp [oddCount,orbit,odd]
    rw [one]
    change 1+oddCount (shortcut x) a=1+a
    rw [ih next]

private theorem runBook {x a b : Nat} (entry : x+1=2^a*b) :
    Book x (orbit x a) a a (3^a-2^a) := by
  have count := runCount entry
  have clock := exact_book x a
  rw [count] at clock
  have eq : 2^a*(orbit x a+1)=3^a*(x+1) := by
    rw [entry,oddRun_endpoint entry]
    ac_rfl
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one,clock] at eq
  have cost := Nat.add_left_cancel (by simpa only [Nat.add_assoc] using eq :
    3^a*x+(additive x a+2^a)=3^a*x+3^a)
  exact ⟨rfl,count,by omega⟩

private theorem pairEE (n : Nat) (phase : n%4=0) :
    Book n (orbit n 2) 2 0 0 ∧ 4*orbit n 2=n := by
  have e0 : n%2=0 := by omega
  have first := shortcut_even e0
  have e1 : shortcut n%2=0 := by omega
  have last := shortcut_even e1
  have even0 : n%2≠1 := by omega
  have even1 : shortcut n%2≠1 := by omega
  refine ⟨⟨rfl,?_,?_⟩,?_⟩
  · simp [oddCount,orbit,even0,even1]
  · simp [additive,orbit,even0,even1]
  · change 4*shortcut (shortcut n)=n
    omega

private theorem pairEO (n : Nat) (phase : n%4=2) :
    Book n (orbit n 2) 2 1 2 ∧ 4*orbit n 2=3*n+2 := by
  have e0 : n%2=0 := by omega
  have first := shortcut_even e0
  have odd : shortcut n%2=1 := by omega
  have last := shortcut_odd odd
  have even0 : n%2≠1 := by omega
  refine ⟨⟨rfl,?_,?_⟩,?_⟩
  · simp [oddCount,orbit,even0,odd]
  · simp [additive,orbit,even0,odd]
  · change 4*shortcut (shortcut n)=3*n+2
    omega

private theorem sourceFirst (t : Nat) :
    Book (Y (sourceIndex t)) ((cut t-1)/2) 2 0 0 := by
  have input : Y (sourceIndex t)=4*((cut t-1)/2) := by unfold Y sourceIndex cut; omega
  have facts := pairEE (Y (sourceIndex t)) (by omega)
  have endpoint : orbit (Y (sourceIndex t)) 2=(cut t-1)/2 := by omega
  simpa only [endpoint] using facts.1

/-- The two physical paths keep separate clocks and exact affine costs. -/
theorem adaptiveEE (t a b : Nat) (factor : cut t+1=2^(a+1)*b)
    (phase : (3^a*b)%4=3) :
    ∃ z, Book (Y (originalIndex t)) z (17+(a+1)+2) (10+(a+1))
          (3^(a+1)*349156+2^17*(3^(a+1)-2^(a+1))) ∧
        Book (Y (sourceIndex t)) z (2+a+2) (a+1)
          (3*(4*(3^a-2^a))+2^(2+a)*2) := by
  have twice : cut t+1=2*(2^a*b) := by rw [factor,Nat.pow_succ]; ac_rfl
  have auxFactor : (cut t-1)/2+1=2^a*b := by omega
  let l := orbit (cut t) (a+1)
  let r := orbit ((cut t-1)/2) a
  have hl : l+1=3*(3^a*b) := by
    dsimp only [l]
    rw [oddRun_endpoint factor,Nat.pow_succ]
    ac_rfl
  have hr : r+1=3^a*b := oddRun_endpoint auxFactor
  have left := pairEE l (by omega)
  have right := pairEO r (by omega)
  have eq : orbit r 2=orbit l 2 := by omega
  refine ⟨orbit l 2,?_,?_⟩
  · have book := compose (compose (cutBook t) (runBook factor)) left.1
    simpa only [Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.add_zero] using book
  · rw [←eq]
    have book := compose (compose (sourceFirst t) (runBook auxFactor)) right.1
    simpa only [Nat.zero_add,Nat.mul_zero,Nat.pow_one,Nat.reducePow] using book

theorem adaptiveConvergence (t a b : Nat) (factor : cut t+1=2^(a+1)*b)
    (phase : (3^a*b)%4=3) (smaller : SmallerLabels (originalIndex t)) :
    Converges (Y (originalIndex t)) := by
  obtain ⟨_,original,source⟩ := adaptiveEE t a b factor phase
  exact sharedReduction original source (sourcePrice t).1 (sourcePrice t).2 smaller

theorem phase3of4 (s : Nat) (smaller : SmallerLabels (originalIndex (3+4*s))) :
    Converges (Y (originalIndex (3+4*s))) := by
  apply adaptiveConvergence (3+4*s) 0 (2273892+3486784401*(3+4*s)) _ _ smaller
  · unfold cut
    omega
  · simp only [Nat.pow_zero,Nat.one_mul]
    omega

theorem selectedEOBooks (s : Nat) :
    Book (Y (originalIndex (9378+32768*s))) (727466412224+2541865828329*s)
      33 16 5436204100 ∧
    Book (Y (sourceIndex (9378+32768*s))) (727466412224+2541865828329*s)
      17 6 80524 := by
  have original : Y (originalIndex (9378+32768*s)) =
      145165270517948+2^33*(59049*s) := by
    rw [inputValue]
    simp only [Nat.reducePow]
    omega
  have source : Y (sourceIndex (9378+32768*s)) =
      130796265545876+2^17*(3486784401*s) := by
    unfold Y sourceIndex
    simp only [Nat.reducePow]
    omega
  rw [original,source]
  constructor
  · have base : Book 145165270517948 727466412224 33 16 5436204100 := by unfold Book; decide
    simpa only [Nat.reducePow,←Nat.mul_assoc] using liftBook base (59049*s)
  · have base : Book 130796265545876 727466412224 17 6 80524 := by unfold Book; decide
    simpa only [Nat.reducePow,←Nat.mul_assoc] using liftBook base (3486784401*s)

theorem selectedEO (s : Nat) (smaller : SmallerLabels (originalIndex (9378+32768*s))) :
    Converges (Y (originalIndex (9378+32768*s))) := by
  obtain ⟨original,source⟩ := selectedEOBooks s
  obtain ⟨rank,price⟩ := sourcePrice (9378+32768*s)
  exact sharedReduction original source rank price smaller

end Base65K2Adaptive
