import Front4bShortExit
import Front4bNR65ExitWords

namespace CollatzCharacterBridge.Front4bShortBankU3

open StagedCylinder (Segment compose)
open A2SecondSwitchWordCompiler (compile_word ValWord)
open A2FirstCrossingFusion (Paid)
open A2BoundedReducer (RemainingBelow)

set_option maxHeartbeats 800000
set_option maxRecDepth 16000

/-- An arbitrary physical run of ones followed by the connector retains its exact additive. -/
theorem connectorBook {X O Y h a : Nat}
    (ones : Segment X O h h (3^h-2^h)) (exit : Segment O Y 5 (8+a) 1117) :
    Segment X Y (h+5) (h+(8+a)) (3^(h+5)+874*2^h) ∧
      2^(h+(8+a))*Y=3^(h+5)*(X+1)+874*2^h := by
  have full := compose ones exit
  have le : (2:Nat)^h≤3^h := Nat.pow_le_pow_left (by decide) _
  have sum : 3^h-2^h+2^h=3^h := Nat.sub_add_cancel le
  have scaled := congrArg (fun n : Nat => 243*n) sum
  change 243*(3^h-2^h+2^h)=243*3^h at scaled
  have cost : (3:Nat)^5*(3^h-2^h)+2^h*1117=3^(h+5)+874*2^h := by
    rw [Nat.pow_add]
    simp only [Nat.reducePow, Nat.mul_add] at scaled ⊢
    omega
  rw [cost] at full
  refine ⟨full,?_⟩
  rw [full.book, Nat.mul_add, Nat.mul_one, Nat.add_assoc]

/-- The observed final valuation pays the exact accumulated connector price. -/
theorem strictDescent {N X O Y h a j S B : Nat}
    (origin : Segment N X j S B) (ones : Segment X O h h (3^h-2^h))
    (exit : Segment O Y 5 (8+a) 1117)
    (price : 3^(h+5)*(X+1)+874*2^h < 2^(h+(8+a))*N) :
    Segment N Y (j+(h+5)) (S+(h+(8+a)))
      (3^(h+5)*B+2^S*(3^(h+5)+874*2^h)) ∧ Y<N := by
  obtain ⟨full, book⟩ := connectorBook ones exit
  exact ⟨compose origin full, Nat.lt_of_mul_lt_mul_left (a:=2^(h+(8+a))) (book ▸ price)⟩

/-- Five ones and a terminal valuation at least seven pay under the stated entry cap. -/
theorem fiveHighDescent {N X O Y a j S B : Nat}
    (height : X+1≤17*N) (strong : 7≤a)
    (origin : Segment N X j S B) (ones : Segment X O 5 5 211)
    (exit : Segment O Y 5 (8+a) 1117) :
    Segment N Y (j+10) (S+(5+(8+a))) (59049*B+2^S*87017) ∧ Y<N := by
  have price : 3^(5+5)*(X+1)+874*2^5 < 2^(5+(8+a))*N := by
    calc
      _ < 1048576*N := by simp only [Nat.reduceAdd, Nat.reducePow]; omega
      _ ≤ _ := Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by decide : 0<(2:Nat))
        (show 20≤5+(8+a) by omega))
  exact strictDescent origin ones exit price

private theorem sixMargins {N X Y : Nat} (height : X+1≤17*N) (pos : 0<Y)
    (book : 524288*Y=59049*(X+1)+27968) : Y<2*N ∧ Y<X := by omega

private theorem endpointData {X Y j S B : Nat} (xp : 0<X) (xo : X%2=1)
    (word : Segment X Y j S B) : 0<Y ∧ Y%2=1 := by
  rw [←A2Header.physical_endpoint word.physical]
  exact ⟨orbit_pos X xp j,orbit_odd X xo j⟩

private theorem consumeBelow {N X Y j S B : Nat} (big : 1<N)
    (pos : 0<Y) (odd : Y%2=1) (small : Y<2*N) (lower : Y<X)
    (full : Segment N Y j S B) : Paid N ∨ RemainingBelow N X := by
  have window : Y<2*N+1 := Nat.lt.step small
  rcases A2CertifiedLanding.reduce_window_certified big full pos odd window with d | m | r
  · exact Or.inl (Or.inl d)
  · exact Or.inl (Or.inr m)
  · exact Or.inr (A2BoundedReducer.remaining_strict r lower)

/-- At valuation six the connector feeds A2 below the actual bank exit. -/
theorem fiveSixReduction {N X O Y j S B : Nat}
    (big : 1<N) (height : X+1≤17*N) (odd : X%2=1)
    (origin : Segment N X j S B) (ones : Segment X O 5 5 211)
    (exit : Segment O Y 5 14 1117) :
    Segment N Y (j+10) (S+19) (59049*B+2^S*87017) ∧
      (Paid N ∨ RemainingBelow N X) := by
  have xp : 0<X := by omega
  obtain ⟨tail, book⟩ := connectorBook (h:=5) (a:=6) ones exit
  have eq : 524288*Y=59049*(X+1)+27968 := book
  have localWord : Segment X Y 10 19 87017 := tail
  obtain ⟨pos,yo⟩ := endpointData xp odd localWord
  obtain ⟨small,lower⟩ := sixMargins height pos eq
  have full : Segment N Y (j+10) (S+19) (59049*B+2^S*87017) := compose origin localWord
  exact ⟨full,consumeBelow big pos yo small lower full⟩

private def witnessWord : List Nat :=
  [1,1,2,2,1,1,2,1,2,1,2,2,1,1,1,1,4,2,1,2,1,1,1,2,1,1,1,2,1,1,1,1,1,1,2,3,2,1,8]

/-- The former out-of-budget witness descends, and the full physical word
    and its exact margin survive on this infinite progression. -/
theorem overpricedWitnessFamily (t : Nat) :
    let N := 153041100710727+3*2^64*t
    let q0 := 145269482315261+3^6*2^56*t
    let Q := 796055587224639+3^29*2^22*t
    let Y := 67243032031099+2*3^40*t
    Segment N (3*q0+2) 6 8 977 ∧ q0<N ∧ q0%9=5 ∧ q0%729=311 ∧
      2048*N≤2187*q0+1953 ∧
      Segment N (3*Q+2) 29 42 259416149496635 ∧ Q%16=15 ∧
      Segment N Y 39 63 15700969024883536883 ∧ Y<N := by
  let N := 153041100710727+3*2^64*t
  let q0 := 145269482315261+3^6*2^56*t
  let Q := 796055587224639+3^29*2^22*t
  let Y := 67243032031099+2*3^40*t
  have old : Segment 153041100710727 435808446945785 6 8 977 :=
    compile_word [1,1,2,2,1,1] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have bank : Segment 153041100710727 2388166761673919 29 42 259416149496635 :=
    compile_word (witnessWord.take 29) (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord,witnessWord,List.take]) (by decide)
  have exactWord : Segment 153041100710727 67243032031099 39 63 15700969024883536883 :=
    compile_word witnessWord (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord,witnessWord]) (by decide)
  have oldShift := StagedCylinder.shifted_segment old 55 1 t
  have bankShift := StagedCylinder.shifted_segment bank 21 1 t
  have endShift := StagedCylinder.shifted_segment exactWord 0 1 t
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact StagedCylinder.cast_segment oldShift (by dsimp [StagedCylinder.offset,N] <;> omega)
      (by dsimp [StagedCylinder.offset,q0] <;> omega)
  · dsimp [N,q0]; omega
  · dsimp [q0]; omega
  · dsimp [q0]; omega
  · dsimp [N,q0]; omega
  · exact StagedCylinder.cast_segment bankShift (by dsimp [StagedCylinder.offset,N] <;> omega)
      (by dsimp [StagedCylinder.offset,Q] <;> omega)
  · dsimp [Q]; omega
  · exact StagedCylinder.cast_segment endShift (by dsimp [StagedCylinder.offset,N] <;> omega)
      (by dsimp [StagedCylinder.offset,Y] <;> omega)
  · dsimp [N,Y]; omega


/-- The NR65 two-ones source pays after four ones and a seven even above
    the starting value on this historical u=3 progression. -/
theorem overpricedFourOnesCapture (t : Nat) :
    let N := 52929599233958727+3*2^54*t
    let q0 := 50241768022859261+3^6*2^46*t
    let Q := 275317565046756639+3^29*2^12*t
    let Y := 98001223105022261+2*3^35*t
    let w := 43556099157787671+44472484532444184*t
    Segment N (3*q0+2) 6 8 977 ∧ q0%729=311 ∧ 2048*N≤2187*q0+1953 ∧
      Segment N (3*Q+2) 29 42 259416149496635 ∧ Q%16=15 ∧
      Segment N Y 34 53 63966112141525249 ∧ Segment w Y 2 2 5 ∧
      w<N ∧ N<Y ∧ A2CertifiedLanding.PaidMeeting N := by
  let N := 52929599233958727+3*2^54*t
  let q0 := 50241768022859261+3^6*2^46*t
  let Q := 275317565046756639+3^29*2^12*t
  let V := 2787590346098410979+2^9*3^33*t
  let Y := 98001223105022261+2*3^35*t
  let w := 43556099157787671+44472484532444184*t
  have oldPivot : Segment 52929599233958727 150725304068577785 6 8 977 :=
    compile_word [1,1,2,2,1,1] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have bank : Segment 52929599233958727 825952695140269919 29 42 259416149496635 :=
    compile_word (witnessWord.take 29) (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord,witnessWord,List.take]) (by decide)
  have beforeLast : Segment 52929599233958727 2787590346098410979 32 45 7087798920120121 :=
    compile_word (witnessWord.take 32) (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord,witnessWord,List.take]) (by decide)
  have lastTwo : Segment 2787590346098410979 98001223105022261 2 8 5 :=
    compile_word [1,7] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have prev : Segment N V 32 45 7087798920120121 :=
    StagedCylinder.cast_segment (StagedCylinder.shifted_segment beforeLast 8 1 t)
      (by dsimp [StagedCylinder.offset,N] <;> omega) (by dsimp [StagedCylinder.offset,V] <;> omega)
  have last : Segment V Y 2 8 5 :=
    StagedCylinder.cast_segment (StagedCylinder.shifted_segment lastTwo 0 33 t)
      (by dsimp [StagedCylinder.offset,V] <;> omega) (by dsimp [StagedCylinder.offset,Y] <;> omega)
  have phase : V%2=1 := by dsimp [V]; omega
  have price : 4*(Y+1)<9*(N+1) := by dsimp [N,Y]; omega
  obtain ⟨_,_,smaller,original,source,paid⟩ :=
    Front4bNR65ExitWords.afterOneThen (b:=7) phase (by decide) prev last price
  have formula : 4*((Y+1)/9)-1=w := by dsimp [Y,w]; omega
  rw [formula] at smaller source
  refine ⟨?_,?_,?_,?_,?_,original,source,smaller,?_,paid⟩
  · exact StagedCylinder.cast_segment (StagedCylinder.shifted_segment oldPivot 45 1 t)
      (by dsimp [StagedCylinder.offset,N] <;> omega) (by dsimp [StagedCylinder.offset,q0] <;> omega)
  · dsimp [q0]; omega
  · dsimp [N,q0]; omega
  · exact StagedCylinder.cast_segment (StagedCylinder.shifted_segment bank 11 1 t)
      (by dsimp [StagedCylinder.offset,N] <;> omega) (by dsimp [StagedCylinder.offset,Q] <;> omega)
  · dsimp [Q]; omega
  · dsimp [N,Y]; omega

def renewalRank (q : Nat) : Nat := 1631*q-1577

/-- B's eight-return word decreases its positive integer rank upon each
    physical activation, with the entire cost charged to the original N. -/
theorem contractingRenewal {N q j S B : Nat} (phase : q%16384=12407)
    (origin : Segment N (3*q+2) j S B) :
    ∃ Q q', Q%16=15 ∧ Segment (3*q+2) (3*Q+2) 4 5 73 ∧
      q'%2=1 ∧ 0<renewalRank q' ∧ renewalRank q'<renewalRank q ∧
      8192*renewalRank q'=6561*renewalRank q ∧
      Segment N (3*q'+2) (j+8) (S+13) (6561*B+2^S*7993) := by
  let t := q/16384
  let Q := 31407+41472*t
  let next := 9937+13122*t
  have hq : q=12407+16384*t := by
    have h := Nat.mod_add_div q 16384
    rw [phase] at h
    exact h.symm
  have bank : Segment (3*q+2) (3*Q+2) 4 5 73 :=
    compile_word [1,1,2,1] (by omega) (by omega) (by omega)
      (by dsimp [Q]; omega) (by simp [ValWord])
      (by change 32*(3*Q+2)=81*(3*q+2)+73; dsimp [Q]; omega)
  have word : Segment (3*q+2) (3*next+2) 8 13 7993 :=
    compile_word [1,1,2,1,1,1,1,5] (by omega) (by omega) (by omega)
      (by dsimp [next]; omega) (by simp [ValWord])
      (by change 8192*(3*next+2)=6561*(3*q+2)+7993; dsimp [next]; omega)
  refine ⟨Q,next,?_,bank,?_,?_,?_,?_,compose origin word⟩
  all_goals dsimp [Q,next,renewalRank] <;> omega


/-- The actual overpriced historical row activates B after three ones
    on this refinement. Its continuation uses the new physical word. -/
theorem historicalU3Renewal (t : Nat) :
    let N := 787157075983704903+3*2^59*t
    let q0 := 747184255718907389+3^6*2^51*t
    let Q := 4094460804647765823+3^29*2^17*t
    let q := 13818805215686209655+3^32*2^14*t
    Segment N (3*q0+2) 6 8 977 ∧ q0%729=311 ∧ 2048*N≤2187*q0+1953 ∧
      Segment N (3*Q+2) 29 42 259416149496635 ∧ Q%16=15 ∧
      Segment N (3*q+2) 32 45 7087798920120121 ∧ q%16384=12407 ∧
      ∃ next, 0<renewalRank next ∧ renewalRank next<renewalRank q ∧
        Segment N (3*next+2) 40 58 46784277401014148057 := by
  let N := 787157075983704903+3*2^59*t
  let q0 := 747184255718907389+3^6*2^51*t
  let Q := 4094460804647765823+3^29*2^17*t
  let q := 13818805215686209655+3^32*2^14*t
  have oldBase : Segment 787157075983704903 2241552767156722169 6 8 977 :=
    compile_word [1,1,2,2,1,1] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have bankBase : Segment 787157075983704903 12283382413943297471 29 42 259416149496635 :=
    compile_word (witnessWord.take 29) (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord,witnessWord,List.take]) (by decide)
  have cutBase : Segment 787157075983704903 41456415647058628967 32 45 7087798920120121 :=
    compile_word (witnessWord.take 32) (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord,witnessWord,List.take]) (by decide)
  have oldPivot : Segment N (3*q0+2) 6 8 977 :=
    StagedCylinder.cast_segment (StagedCylinder.shifted_segment oldBase 50 1 t)
      (by dsimp [StagedCylinder.offset,N] <;> omega) (by dsimp [StagedCylinder.offset,q0] <;> omega)
  have bank : Segment N (3*Q+2) 29 42 259416149496635 :=
    StagedCylinder.cast_segment (StagedCylinder.shifted_segment bankBase 16 1 t)
      (by dsimp [StagedCylinder.offset,N] <;> omega) (by dsimp [StagedCylinder.offset,Q] <;> omega)
  have cut : Segment N (3*q+2) 32 45 7087798920120121 :=
    StagedCylinder.cast_segment (StagedCylinder.shifted_segment cutBase 13 1 t)
      (by dsimp [StagedCylinder.offset,N] <;> omega) (by dsimp [StagedCylinder.offset,q] <;> omega)
  have phase : q%16384=12407 := by dsimp [q]; omega
  obtain ⟨_,next,_,_,_,positive,lower,_,full⟩ := contractingRenewal phase cut
  exact ⟨oldPivot,by dsimp [q0]; omega,by dsimp [N,q0]; omega,bank,
    by dsimp [Q]; omega,cut,phase,next,positive,lower,full⟩

end CollatzCharacterBridge.Front4bShortBankU3
