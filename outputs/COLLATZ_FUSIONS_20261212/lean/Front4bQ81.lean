import Q81High

namespace CollatzCharacterBridge.Front4bQ81

open StagedCylinder (Segment compose)

private theorem edge {x y a : Nat} (xp : 0<x) (xo : x%2=1)
    (yp : 0<y) (yo : y%2=1) (pa : 1≤a) (factor : 3*x+1=2^a*y) :
    Segment x y 1 a 1 :=
  ⟨A2Header.Physical.edge xp xo yp yo pa factor, factor.symm⟩

/-- The Front4b side supplies the wider state of Q81High.sixAlignment. -/
theorem reverseLocalC6 {Y A : Nat}
    (ap : 0<A) (ao : A%2=1) (wide : Y=48*A+1)
    (guard : (27*A+1)%512=256) :
    ∃ e L, 1≤e ∧ 0<L ∧ L%2=1 ∧
      Segment Y L 3 (12+e) 4117 ∧ Segment A L 4 (8+e) 259 := by
  let W := 36*A+1
  let B := (27*A+1)/256
  have bw : 27*A+1=256*B := by dsimp [B]; omega
  have bp : 0<B := by omega
  have bo : B%2=1 := by dsimp [B]; omega
  have entry : Segment Y W 1 2 1 :=
    edge (by omega) (by omega) (by dsimp [W]; omega) (by dsimp [W]; omega)
      (by decide) (by change 3*Y+1=4*W; dsimp [W]; omega)
  have next := Q81High.sixAlignment (U := A) (W := W) (B := B) (k := 1)
    ap ao bp bo rfl bw
  change Segment A (1+4*B) 3 6 65 ∧ Segment W B 1 10 1 ∧
    B<1+4*B ∧ 1+4*B<W at next
  let L := oddPart (3*B+1)
  have ⟨lp,lo⟩ := oddPart_pos_and_odd (3*B+1) (by omega)
  obtain ⟨e,factor⟩ := oddPart_factor (3*B+1) (by omega)
  change 0<L at lp
  change L%2=1 at lo
  change 3*B+1=2^e*L at factor
  have ep : 1≤e := by
    cases e with
    | zero => simp at factor; omega
    | succ e => omega
  have lifted : 3*(1+4*B)+1=2^(e+2)*L := by
    rw [Nat.pow_add]
    calc
      _ = 4*(3*B+1) := by omega
      _ = 4*(2^e*L) := congrArg (4*·) factor
      _ = _ := by change 4*(2^e*L)=2^e*4*L; ac_rfl
  have original : Segment Y L 3 (12+e) 4117 :=
    compose (compose entry next.2.1) (edge bp bo lp lo ep factor)
  have auxiliary : Segment A L 4 (8+e) 259 := by
    have tail := compose next.1 (edge (by omega) (by omega) lp lo (by omega : 1≤e+2) lifted)
    simpa only [show 6+(e+2)=8+e by omega] using tail
  exact ⟨e,L,ep,lp,lo,original,auxiliary⟩

/-- Preserve the original origin N and the independent paid source w. -/
theorem reverseCaptureC6 {N w Y A h S C j R D : Nat}
    (original : Segment N Y h S C) (source : Segment w A j R D)
    (wp : 0<w) (wo : w%2=1) (price : w<N)
    (ap : 0<A) (ao : A%2=1) (wide : Y=48*A+1)
    (guard : (27*A+1)%512=256) :
    ∃ e L, 1≤e ∧ 0<L ∧ L%2=1 ∧ 0<w ∧ w%2=1 ∧ w<N ∧
      Segment N L (h+3) (S+(12+e)) (27*C+2^S*4117) ∧
      Segment w L (j+4) (R+(8+e)) (81*D+2^R*259) := by
  obtain ⟨e,L,ep,lp,lo,first,second⟩ := reverseLocalC6 ap ao wide guard
  exact ⟨e,L,ep,lp,lo,wp,wo,price,compose original first,compose source second⟩

end CollatzCharacterBridge.Front4bQ81
