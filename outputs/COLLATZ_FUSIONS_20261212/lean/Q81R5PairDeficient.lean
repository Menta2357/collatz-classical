import Q81R5Historical
import Q81HighConsumers

namespace CollatzCharacterBridge.Q81R5PairDeficient

open Q81R5Historical StagedCylinder A2SecondSwitchWordCompiler A2CertifiedLanding

set_option maxHeartbeats 1500000
set_option maxRecDepth 15000

def k (h : Nat) : Nat := 323585 + 2^19*h
def A (h : Nat) : Nat := 8472726560046105445551381258170444429516201725811 +
  13727899689556711717037247005159683270966953639936*h
def W (h : Nat) : Nat := 12709089840069158168327071887255666644274302588717 +
  20591849534335067575555870507739524906450430459904*h
def U (h : Nat) : Nat := 4765908690025934313122651957720874991602863470769 +
  7721943575375650340833451440402321839918911422464*h
def V (h : Nat) : Nat := 848229354255104031803323553998661589081661980029 +
  1374340055285363549430563012708323393872286725336*h
def m (h : Nat) : Nat := 212057338563776007950830888499665397270415495007 +
  343585013821340887357640753177080848468071681334*h
def word : List Nat := [1,1,3,2,4,2,1,2,1]

theorem residue (h : Nat) : k h % 2^19 = 323585 := by
  unfold k
  omega

theorem outside_residues (h : Nat) :
    k h % 2^19 ≠ 61441 ∧ k h % 2^19 ≠ 3207169 % 2^19 ∧
    k h % 2^19 ≠ 24702977 % 2^19 := by
  rw [residue]
  decide

theorem bounds (h : Nat) : 0 < m h ∧ m h % 2 = 1 ∧ m h < N (k h) := by
  unfold m N k
  omega

theorem four_m_one (h : Nat) : V h = 4*m h+1 := by
  unfold V m
  omega

theorem tail (h : Nat) : Segment (Y (k h)) (V h) 9 17 275707 := by
  have book : 2^total word*V h=3^word.length*Y (k h)+cost word := by
    change 2^17*V h=3^9*Y (k h)+275707
    unfold V Y k
    omega
  exact compile_word word (by unfold Y k; omega) (phases (k h)).2.2
    (by unfold V; omega) (by unfold V; omega)
    (by simp [word, ValWord]) book

theorem whole (h : Nat) : Segment (N (k h)) (V h) 99 155
    1634598501096190611400583351005248748828937696539 := by
  have hs := compose (history (k h)).2 (tail h)
  simpa only [Nat.reduceAdd, Nat.reduceMul, Nat.reducePow] using hs

private theorem fixed (word : List Nat) {x y : Nat}
    (xp : 0<x) (xo : x%2=1) (yp : 0<y) (yo : y%2=1)
    (valid : ValWord word)
    (book : 2^total word*y=3^word.length*x+cost word) :
    Segment x y word.length (total word) (cost word) :=
  compile_word word xp xo yp yo valid book

theorem first (h : Nat) : Segment (Y (k h)) (A h) 1 1 1 := by
  exact fixed [1] (by unfold Y k; omega) (phases (k h)).2.2
    (by unfold A; omega) (by unfold A; omega) (by simp [ValWord])
    (by change 2*A h=3*Y (k h)+1; unfold A Y k; omega)

theorem second (h : Nat) : Segment (A h) (W h) 1 1 1 := by
  exact fixed [1] (by unfold A; omega) (by unfold A; omega)
    (by unfold W; omega) (by unfold W; omega) (by simp [ValWord])
    (by change 2*W h=3*A h+1; unfold A W; omega)

theorem third (h : Nat) : Segment (W h) (U h) 1 3 1 := by
  exact fixed [3] (by unfold W; omega) (by unfold W; omega)
    (by unfold U; omega) (by unfold U; omega) (by simp [ValWord])
    (by change 8*U h=3*W h+1; unfold W U; omega)

theorem first_three (h : Nat) :
    Segment (Y (k h)) (U h) 3 5 19 := by
  have path3 := compose (compose (first h) (second h)) (third h)
  simpa only [Nat.reduceAdd, Nat.reduceMul, Nat.reducePow] using path3

theorem meeting (h : Nat) : ∃ z a, 1≤a ∧
    Segment (N (k h)) z 100 (157+a)
      4949467429455162550395615204038130090851060981585 ∧
    Segment (m h) z 1 a 1 ∧ 0<z ∧ z%2=1 ∧ step (V h)=z := by
  obtain ⟨a,ha,small⟩ := Q81HighConsumers.physical_next (m h)
    (bounds h).1 (bounds h).2.1
  have zp : 0<step (m h) := step_pos _
  have zo : step (m h)%2=1 := step_odd _
  have eq : 3*V h+1=4*(3*m h+1) := by rw [four_m_one]; omega
  have book : 2^(a+2)*step (m h)=3*V h+1 := by
    rw [eq, Nat.pow_add]
    have sb : 2^a*step (m h)=3*m h+1 := by
      simpa [orbit, Nat.pow_one] using small.book
    rw [Nat.mul_comm (2^a) (2^2), Nat.mul_assoc, sb]
  have edge : Segment (V h) (step (m h)) 1 (a+2) 1 :=
    fixed [a+2] (by unfold V; omega) (by unfold V; omega) zp zo
      (by simp [ValWord]) (by simpa using book)
  have fromN := compose (whole h) edge
  have same : step (V h)=step (m h) := by
    simpa [orbit] using A2Header.physical_endpoint edge.physical
  refine ⟨step (m h),a,ha,?_,small,zp,zo,same⟩
  have costEq : 3*1634598501096190611400583351005248748828937696539 +
      2^155 = 4949467429455162550395615204038130090851060981585 := by decide
  simpa only [Nat.reduceAdd, Nat.add_assoc, Nat.add_comm a 2,
    ← Nat.add_assoc 155 2 a, Nat.reducePow, Nat.reduceMul,
    Nat.mul_one, costEq] using fromN

theorem same_next (h : Nat) : step (V h)=step (m h) := by
  obtain ⟨z,_,_,_,small,_,_,same⟩ := meeting h
  have fromM : step (m h)=z := by
    simpa [orbit] using A2Header.physical_endpoint small.physical
  exact same.trans fromM.symm

theorem paid (h : Nat) : PaidMeeting (N (k h)) := by
  obtain ⟨z,a,_,big,small,zp,zo,_⟩ := meeting h
  exact ⟨m h,z,100,157+a,_,1,a,1,(bounds h).1,(bounds h).2.1,
    (bounds h).2.2,zp,zo,big,small⟩

end CollatzCharacterBridge.Q81R5PairDeficient
