import Front4bValuationTwo
import Front4bRuptureThree

namespace CollatzCharacterBridge.Front4bValuationTwoWitness

open StagedCylinder (Segment compose)
open A2Header (physical_endpoint)
open A2CertifiedLanding (PaidMeeting)
open A2SecondSwitchWordCompiler (compile_word ValWord)
open Front4bRuptureThree (seed cut cutHistory)

set_option maxHeartbeats 900000
set_option maxRecDepth 16000

/-- In the same historical orbit the two-one source pays and every
single-return source is above the original seed. -/
theorem discriminatingWitness :
    let N := seed 11222303146079099331884490
    let T := 69059570202210228646130479631691421114532546969
    let w := 30693142312093434953835768725196187162014465319
    N=39746871178234882967454873469358267043937362759 ∧
      w<N ∧ N<T ∧ N≤(2*T-1)/3 ∧
      Segment N T 80 126 759522314663777225929780358232569528057 ∧
      Segment w T 2 2 5 ∧ orbit N 80=orbit w 2 ∧ PaidMeeting N ∧
      (∀ s a, Segment s T 1 a 1 → N<s) := by
  let N := seed 11222303146079099331884490
  let V := 582032920881179210976441243974090660257459490503
  let Q := 982180553986989918522744599206277989184462890225
  let R := 736635415490242438892058449404708491888347167669
  let T := 69059570202210228646130479631691421114532546969
  let w := 30693142312093434953835768725196187162014465319
  have a : Segment (cut 11222303146079099331884490)
      100819572634780851327264993065062363397326809767 9 20 615905 :=
    compile_word [6,1,1,1,2,1,2,3,3] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have b : Segment 100819572634780851327264993065062363397326809767
      242240191427049743246405866516067199554392528891 9 13 31211 :=
    compile_word [1,1,2,1,2,1,2,1,2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have c : Segment 242240191427049743246405866516067199554392528891 V 9 13 39023 :=
    compile_word [1,2,1,2,1,2,1,1,2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have history : Segment N V 75 115 3077230265745079737361264668902120291 :=
    compose (cutHistory 11222303146079099331884490) (compose (compose a b) c)
  have interrupt : Segment V Q 3 4 19 :=
    compile_word [1,1,2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have two : Segment Q R 1 2 1 :=
    compile_word [2] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  have five : Segment R T 1 5 1 :=
    compile_word [5] (by decide) (by decide) (by decide) (by decide)
      (by simp [ValWord]) (by decide)
  obtain ⟨_,_,_,price,original,source,paid⟩ :=
    Front4bValuationTwo.captureTwoOnes history interrupt two five (by decide) (by decide)
  have truncation : Q/2^5=w := by decide
  rw [truncation] at price source
  have originalBook : Segment N T 80 126 759522314663777225929780358232569528057 :=
    original
  have sourceBook : Segment w T 2 2 5 := source
  have meeting : orbit N 80=orbit w 2 :=
    (physical_endpoint originalBook.physical).trans (physical_endpoint sourceBook.physical).symm
  have singleGap : 3*N+1<2*T := by decide
  refine ⟨by decide,price,by decide,by decide,originalBook,sourceBook,meeting,paid,?_⟩
  intro s e edge
  have positive : 1≤e := (CogenticTruncation.physical_bound edge.physical).1
  have power : (2:Nat)≤2^e := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) positive
  have bound := Nat.mul_le_mul_right T power
  rw [edge.book] at bound
  omega

end CollatzCharacterBridge.Front4bValuationTwoWitness
