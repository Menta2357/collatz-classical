import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.Q81High

open StagedCylinder (Segment compose)
open A2SecondSwitchWordCompiler (ValWord compile_word)

private theorem edge {x y a : Nat} (posX : 0<x) (oddX : x%2=1)
    (posY : 0<y) (oddY : y%2=1) (valuation : 1≤a) (factor : 3*x+1=2^a*y) :
    Segment x y 1 a 1 :=
  ⟨A2Header.Physical.edge posX oddX posY oddY valuation factor, factor.symm⟩

/-- For c=6 and subsequent auxiliary valuation d=k+9, the two sides
reach 1+2^(k+1)*B and B with a strict decrease of their maximum. -/
theorem sixAlignment {U W B k : Nat}
    (uPos : 0<U) (uOdd : U%2=1) (bPos : 0<B) (bOdd : B%2=1)
    (wide : W=36*U+1) (factor : 27*U+1=2^(k+7)*B) :
    let A := 1+2^(k+1)*B
    Segment U A 3 6 65 ∧ Segment W B 1 (k+9) 1 ∧ B<A ∧ A<W := by
  let A := 1+2^(k+1)*B
  change Segment U A 3 6 65 ∧ Segment W B 1 (k+9) 1 ∧ B<A ∧ A<W
  have evenPart : 2^(k+1)*B=2*(2^k*B) := by
    rw [Nat.pow_add]
    simp only [Nat.pow_one]
    ac_rfl
  have aPos : 0<A := by dsimp [A]; omega
  have aOdd : A%2=1 := by dsimp [A]; rw [evenPart]; omega
  have book : 64*A=27*U+65 := by
    have power : (2:Nat)^(k+7)=64*2^(k+1) := by
      rw [show k+7=6+(k+1) by omega, Nat.pow_add]
    have bound := factor
    rw [power, Nat.mul_assoc] at bound
    dsimp [A]
    omega
  have original : Segment U A 3 6 65 :=
    compile_word [3,2,1] uPos uOdd aPos aOdd (by simp [ValWord])
      (by change 64*A=27*U+65; exact book)
  have auxFactor : 3*W+1=2^(k+9)*B := by
    calc
      3*W+1 = 4*(27*U+1) := by omega
      _ = 4*(2^(k+7)*B) := congrArg (4*·) factor
      _ = 2^(k+9)*B := by
        have power : (2:Nat)^(k+9)=2^(k+7)*4 :=
          calc
            _ = 2^((k+7)+2) := congrArg ((2:Nat)^·) (by omega)
            _ = _ := Nat.pow_add 2 (k+7) 2
        rw [power]
        ac_rfl
  have powered : 1≤(2:Nat)^k := Nat.one_le_two_pow
  have scaled := Nat.mul_le_mul_right B powered
  simp only [Nat.one_mul] at scaled
  refine ⟨original, edge (by omega) (by omega) bPos bOdd (by omega) auxFactor,
    ?_, by omega⟩
  dsimp [A]
  rw [evenPart]
  omega

/-- At d=10, the next exact valuation on the B side is arbitrary. -/
theorem sixMeeting {N w U W B L e h S C j R D : Nat}
    (original : Segment N U h S C) (auxiliary : Segment w W j R D)
    (wPos : 0<w) (wOdd : w%2=1) (price : w<N)
    (uPos : 0<U) (uOdd : U%2=1) (bPos : 0<B) (bOdd : B%2=1)
    (lPos : 0<L) (lOdd : L%2=1) (ePos : 1≤e)
    (wide : W=36*U+1) (factor : 27*U+1=256*B)
    (last : 3*B+1=2^e*L) :
    0<w ∧ w%2=1 ∧ w<N ∧
      Segment N L (h+4) (S+(6+(e+2))) (3^4*C+2^S*259) ∧
      Segment w L (j+2) (R+(10+e)) (9*D+2^R*1027) := by
  have aligned := sixAlignment (k := 1) uPos uOdd bPos bOdd wide factor
  change Segment U (1+4*B) 3 6 65 ∧ Segment W B 1 10 1 ∧
    B<1+4*B ∧ 1+4*B<W at aligned
  have originalEdge : 3*(1+4*B)+1=2^(e+2)*L := by
    rw [Nat.pow_add]
    calc
      _ = 4*(3*B+1) := by omega
      _ = 4*(2^e*L) := congrArg (4*·) last
      _ = _ := by change 4*(2^e*L)=2^e*4*L; ac_rfl
  have first : Segment U L 4 (6+(e+2)) 259 :=
    compose aligned.1 (edge (by omega) (by omega) lPos lOdd (by omega) originalEdge)
  have second : Segment W L 2 (10+e) 1027 :=
    compose aligned.2.1 (edge bPos bOdd lPos lOdd ePos last)
  exact ⟨wPos, wOdd, price, compose original first, compose auxiliary second⟩

end CollatzCharacterBridge.Q81High
