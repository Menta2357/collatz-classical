import Front4bRuptureThree

namespace CollatzCharacterBridge.Front4bR78

open StagedCylinder (Segment compose cast_segment shifted_segment)
open A2Header (physical_endpoint)
open A2CertifiedLanding (PaidMeeting)
open A2SecondSwitchWordCompiler (compile_word ValWord)
open Front4bRuptureThree (seed cut cutHistory)

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

/-- The two physical books supply the R78 congruences and the exact source
price. The book of `(1,1,2)` already supplies the ternary phase. -/
theorem exitFiveSource {N V Q Y : Nat}
    (interrupt : Segment V Q 3 4 19) (five : Segment Q Y 1 5 1) :
    let w := (Q-13)/24
    Q%32=21 ∧ Q%3=1 ∧ Y%9=8 ∧ 0<w ∧ w%2=1 ∧
      24*w+13=Q ∧ 9*w+5=4*Y ∧ w=(4*Y-5)/9 ∧ (w<N ↔ Q<24*N+13) := by
  let w := (Q-13)/24
  have pair : 16*Q=27*V+19 := interrupt.book
  have edge : 32*Y=3*Q+1 := five.book
  have yo : Y%2=1 := (physical_endpoint five.physical) ▸ step_odd Q
  have combined : 512*Y=81*V+73 := by omega
  have yPhase : Y%9=8 := by
    have residues := congrArg (fun x : Nat => x%9) combined
    change (512*Y)%9=(81*V+73)%9 at residues
    rw [Nat.mul_mod 512 Y 9,Nat.add_mod (81*V) 73 9,Nat.mul_mod 81 V 9] at residues
    simp only [Nat.reduceMod,Nat.zero_mul,Nat.zero_mod,Nat.zero_add] at residues
    clear combined pair edge yo interrupt five
    omega
  let t := Y/18
  have ySplit : Y=18*t+17 := by
    clear combined pair edge interrupt five
    dsimp only [t]
    omega
  have qSplit : Q=192*t+181 := by omega
  have wSplit : w=8*t+7 := by
    dsimp only [w]
    clear combined pair edge yo yPhase ySplit interrupt five
    omega
  change Q%32=21 ∧ Q%3=1 ∧ Y%9=8 ∧ 0<w ∧ w%2=1 ∧
    24*w+13=Q ∧ 9*w+5=4*Y ∧ w=(4*Y-5)/9 ∧ (w<N ↔ Q<24*N+13)
  rw [wSplit,qSplit,ySplit]
  clear combined pair edge yo yPhase ySplit qSplit wSplit interrupt five
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

/-- Transpose the valuation-five case of `nr58_two_return_capture` into the
physical `Segment` kernel. The source and original have independent books. -/
theorem captureAtFive {N V Q Y j S B : Nat}
    (origin : Segment N V j S B) (interrupt : Segment V Q 3 4 19)
    (five : Segment Q Y 1 5 1) (price : Q<24*N+13) :
    let w := (Q-13)/24
    0<w ∧ w%2=1 ∧ w<N ∧
      Segment N Y (j+4) (S+9) (81*B+2^S*73) ∧
      Segment w Y 2 2 5 ∧ PaidMeeting N := by
  let w := (Q-13)/24
  obtain ⟨_,_,_,wp,wo,_,book,_,paid⟩ := exitFiveSource (N:=N) interrupt five
  have yp : 0<Y := (physical_endpoint five.physical) ▸ step_pos Q
  have yo : Y%2=1 := (physical_endpoint five.physical) ▸ step_odd Q
  have original : Segment N Y (j+4) (S+9) (81*B+2^S*73) :=
    compose origin (compose interrupt five)
  have source : Segment w Y 2 2 5 :=
    compile_word [1,1] wp wo yp yo (by simp [ValWord]) book.symm
  exact ⟨wp,wo,paid.mpr price,original,source,
    ⟨w,Y,_,_,_,_,_,_,wp,wo,paid.mpr price,yp,yo,original,source⟩⟩

private theorem lifted {u Y j D B : Nat} (t pad : Nat) (entry : Segment (cut u) Y j D B) :
    Segment (cut (u+2^(D+pad)*t)) (Y+2^(pad+1)*3^(49+j)*t) j D B := by
  have exponent : D+1+pad=D+pad+1 := by omega
  apply cast_segment (shifted_segment entry pad 49 t)
  · simp only [StagedCylinder.offset,cut,exponent,Nat.pow_succ 2 (D+pad),Nat.mul_add]
    ac_rfl
  · rfl

/-- The historical Front4b progression remains above `N` at the meeting.
The independent two-ones source pays throughout the progression. -/
theorem realizedProgression (t : Nat) :
    let u := 1622008461670733919690+9087431093208829919232*t
    let V := 59082804509332591676658658913997021712120711+2^10*3^87*t
    let Q := 99702232609498748454361486917369974139203701+64*3^90*t
    let Y := 9347084307140507667596389398503435075550347+2*3^91*t
    let w := 4154259692062447852265061954890415589133487+8*3^89*t
    seed u=5744788795743620608465959454726918922937159+3^18*2^116*t ∧
      u%129140163=0 ∧ V%3=1 ∧ Q<24*seed u+13 ∧ seed u<Y ∧
      Segment (seed u) V 69 106 4046081017982578567055369844388507 ∧
      Segment V Q 3 4 19 ∧ Segment Q Y 1 5 1 ∧
      Segment (seed u) Y 73 115 333655026060855151695277554770985739 ∧
      w=(Q-13)/24 ∧ 0<w ∧ w%2=1 ∧ w<seed u ∧
      Segment w Y 2 2 5 ∧ PaidMeeting (seed u) := by
  let u := 1622008461670733919690+9087431093208829919232*t
  let V := 59082804509332591676658658913997021712120711+2^10*3^87*t
  let Q := 99702232609498748454361486917369974139203701+64*3^90*t
  let Y := 9347084307140507667596389398503435075550347+2*3^91*t
  let w := 4154259692062447852265061954890415589133487+8*3^89*t
  have a : Segment (cut 1622008461670733919690)
      14571892933829421245713077728619767066995367 9 20 615905 :=
    compile_word [6,1,1,1,2,1,2,3,3] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have b : Segment 14571892933829421245713077728619767066995367
      35012032301826720993575501578664901755330791 9 13 31211 :=
    compile_word [1,1,2,1,2,1,2,1,2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have c : Segment 35012032301826720993575501578664901755330791
      59082804509332591676658658913997021712120711 3 4 19 :=
    compile_word [1,1,2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have base : Segment (cut 1622008461670733919690)
      59082804509332591676658658913997021712120711 21 37 1374157775825 :=
    compose (compose a b) c
  have path : Segment (cut u) V 21 37 1374157775825 :=
    cast_segment (lifted (3^17*t) 9 base)
      (congrArg cut (by dsimp only [u]; omega)) (by dsimp only [V]; omega)
  have original : Segment (seed u) V 69 106 4046081017982578567055369844388507 :=
    compose (cutHistory u) path
  have baseInterrupt : Segment 59082804509332591676658658913997021712120711
      99702232609498748454361486917369974139203701 3 4 19 :=
    compile_word [1,1,2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have baseFive : Segment 99702232609498748454361486917369974139203701
      9347084307140507667596389398503435075550347 1 5 1 :=
    compile_word [5] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have interrupt : Segment V Q 3 4 19 := shifted_segment baseInterrupt 5 87 t
  have five : Segment Q Y 1 5 1 := shifted_segment baseFive 0 90 t
  have seedSlope : seed u=5744788795743620608465959454726918922937159+3^18*2^116*t := by
    dsimp only [u,seed]; omega
  have price : Q<24*seed u+13 := by rw [seedSlope]; dsimp only [Q]; omega
  have height : seed u<Y := by rw [seedSlope]; dsimp only [Y]; omega
  have sameSource : w=(Q-13)/24 := by dsimp only [w,Q]; omega
  have outsideEarly : u%129140163=0 := by dsimp only [u]; omega
  have vPhase : V%3=1 := by dsimp only [V]; omega
  obtain ⟨wp,wo,wl,whole,source,paid⟩ := captureAtFive original interrupt five price
  rw [←sameSource] at wp wo wl source
  exact ⟨seedSlope,outsideEarly,vPhase,price,height,
    original,interrupt,five,whole,sameSource,wp,wo,wl,source,paid⟩

end CollatzCharacterBridge.Front4bR78
