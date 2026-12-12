import CogenticBase65P2

namespace K2D12

open CollatzCharacterBridge.CoberturaInverted
open Base0Length32 Base0PhaseTwoMinimum Base0Base65Minimum Base65K2 TerrasClock

def baseParameter (a : Nat) : Nat := 29+64*a
def lowerCut (a : Nat) : Nat := 4739954134+10460353203*a
def upperCut (a : Nat) : Nat := 127978761613+282429536481*a
def branch (h : Nat) : Nat := 19+512*h
def parameter (h : Nat) : Nat := 1245+32768*h
def aligned (h : Nat) : Nat := 686767494348+18075490334784*h
def sourceIndex (h : Nat) : Nat := 7536543147+198359290368*h
def meeting (h : Nat) : Nat := 128768905190+3389154437772*h

private theorem compose {x y z p q a b c d : Nat}
    (first : Book x y p a c) (last : Book y z q b d) :
    Book x z (p+q) (a+b) (3^b*c+2^p*d) := by
  refine ⟨?_,?_,?_⟩
  · rw [orbit_add,first.1,last.1]
  · rw [oddCount_add,first.1,first.2.1,last.2.1]
  · rw [additive_add,first.1,first.2.2,last.2.1,last.2.2]

theorem parameter_eq (h : Nat) : baseParameter (branch h)=parameter h := by
  unfold baseParameter branch parameter
  omega

theorem translate (a : Nat) : upperCut a+5=27*lowerCut a := by
  unfold upperCut lowerCut
  omega

theorem aligned_phase (h : Nat) :
    8*aligned h=27*(lowerCut (branch h)+1) ∧ aligned h%64=12 := by
  unfold aligned lowerCut branch
  constructor <;> omega

private theorem invert_residue (a : Nat) (rem : (429+225*a)%512=96) :
    a%512=19 := by
  have scaled : (289*(429+225*a))%512=96 := by
    rw [Nat.mul_mod,rem]
  have expanded : 289*(429+225*a)=512*(242+127*a)+(77+a) := by
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.reduceMul]
    omega
  rw [expanded,Nat.mul_add_mod] at scaled
  omega

/-- In the physical family of upper cuts, phase 12 fixes the entire cylinder. -/
theorem guard_iff (a : Nat) :
    (∃ D : Nat, 8*D=27*(lowerCut a+1) ∧ D%64=12) ↔ a%512=19 := by
  constructor
  · rintro ⟨D,eq,phase⟩
    have scaled : 27*(lowerCut a+1)=512*(249958518+551620188*a)+(429+225*a) := by
      unfold lowerCut
      omega
    have remD : (8*D)%512=96 := by
      calc
        _ = (D*8)%(64*8) := by rw [Nat.mul_comm 8 D]
        _ = (D%64)*8 := Nat.mul_mod_mul_right 8 D 64
        _ = 96 := by rw [phase]
    have rem : (429+225*a)%512=96 := by
      rwa [eq,scaled,Nat.mul_add_mod] at remD
    exact invert_residue a rem
  · intro phase
    have eq : a=branch (a/512) := by unfold branch; omega
    rw [eq]
    exact ⟨aligned (a/512),aligned_phase _⟩

/-- The two historical prefixes, before changing to the new source. -/
theorem historical_prefixes (a : Nat) :
    Book (Y (originalIndex (baseParameter a))) (upperCut a) 24 14 47024932 ∧
      Book (Y (Base65K2Adaptive.sourceIndex (baseParameter a))) (lowerCut a) 8 1 64 := by
  have origin : Y (originalIndex (baseParameter a))=448910985404+2^24*(59049*a) := by
    rw [inputValue]
    unfold baseParameter
    simp only [Nat.reducePow]
    omega
  have oldSource : Y (Base65K2Adaptive.sourceIndex (baseParameter a))=
      404476086080+2^8*(3486784401*a) := by
    unfold Y Base65K2Adaptive.sourceIndex baseParameter
    simp only [Nat.reducePow]
    omega
  constructor
  · have base : Book 448910985404 127978761613 24 14 47024932 := by unfold Book; decide
    rw [origin,upperCut]
    simpa only [Nat.reducePow,Nat.reduceMul,←Nat.mul_assoc] using liftBook base (59049*a)
  · have base : Book 404476086080 4739954134 8 1 64 := by unfold Book; decide
    rw [oldSource,lowerCut]
    simpa only [Nat.reducePow,Nat.reduceMul,←Nat.mul_assoc] using liftBook base (3486784401*a)

theorem aligned_book (h : Nat) :
    Book (Y (originalIndex (parameter h))) (aligned h-4) 27 14 47024932 := by
  let q : Nat := 25435833123+669462604992*h
  have high : 184+216*q=upperCut (branch h) := by unfold upperCut branch q; omega
  have out : 23+27*q=aligned h-4 := by unfold aligned q; omega
  have step := (Base65SlopeSync.cogenticAlign q).2
  rw [high,out] at step
  have before := (historical_prefixes (branch h)).1
  rw [parameter_eq] at before
  simpa only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul,Nat.add_zero] using compose before step

theorem source_value (h : Nat) : Y (sourceIndex h)=lowerCut (branch h)-2 := by
  unfold Y sourceIndex lowerCut branch
  omega

theorem rank_zero (h : Nat) : (sourceIndex h+2)%2=1 := by
  unfold sourceIndex
  omega

theorem source_price (h : Nat) : Y (sourceIndex h)<Y (originalIndex (parameter h)) := by
  rw [inputValue]
  unfold Y sourceIndex parameter
  omega

theorem original_book (h : Nat) :
    Book (Y (originalIndex (parameter h))) (meeting h) 31 15 1214816620 := by
  have base : Book 686767494344 128768905190 4 1 8 := by unfold Book; decide
  have input : aligned h-4=686767494344+2^4*(1129718145924*h) := by
    unfold aligned
    simp only [Nat.reducePow]
    omega
  have output : meeting h=128768905190+3^1*(1129718145924*h) := by
    unfold meeting
    simp only [Nat.reducePow]
    omega
  have suffix : Book (aligned h-4) (meeting h) 4 1 8 := by
    rw [input,output]
    exact liftBook base (1129718145924*h)
  simpa only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] using compose (aligned_book h) suffix

theorem source_book (h : Nat) :
    Book (Y (sourceIndex h)) (meeting h) 7 4 211 := by
  have base : Book 203486664989 128768905190 7 4 211 := by unfold Book; decide
  have input : Y (sourceIndex h)=203486664989+2^7*(41841412812*h) := by
    unfold Y sourceIndex
    simp only [Nat.reducePow]
    omega
  have output : meeting h=128768905190+3^4*(41841412812*h) := by
    unfold meeting
    simp only [Nat.reducePow]
    omega
  rw [input,output]
  exact liftBook base (41841412812*h)

theorem convergence_under_smaller (h : Nat)
    (smaller : SmallerLabels (originalIndex (parameter h))) :
    Converges (Y (originalIndex (parameter h))) := by
  have odd := rank_zero h
  have rank : RankAtMostTwo (sourceIndex h) := by unfold RankAtMostTwo; omega
  exact sharedReduction (original_book h) (source_book h) rank (source_price h) smaller

theorem convergence_on_D12 (a D : Nat) (physical : 8*D=27*(lowerCut a+1))
    (phase : D%64=12) (smaller : SmallerLabels (originalIndex (baseParameter a))) :
    Converges (Y (originalIndex (baseParameter a))) := by
  have residue := (guard_iff a).mp ⟨D,physical,phase⟩
  have eq : a=branch (a/512) := by unfold branch; omega
  have same : baseParameter a=parameter (a/512) := by
    calc
      baseParameter a=baseParameter (branch (a/512)) := congrArg baseParameter eq
      _ = parameter (a/512) := parameter_eq _
  rw [same] at smaller ⊢
  exact convergence_under_smaller _ smaller

end K2D12
