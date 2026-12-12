import Front4bShortConnectorsFusion

namespace CollatzCharacterBridge.Front4bOverrunTwoB8

open StagedCylinder (Segment compose)
open Front4bB8Debt (Admitted)
open A2SecondSwitchWordCompiler (ValWord compile_word)

def narrowCut (g : Nat) : Nat :=
  1021689160215576562171056819647261745945663143670659+2*3^107*g

/-- The narrow cylinder fixes every bit of the local seven-return word. -/
theorem cylinderPhase {g : Nat} (branch : g%8192=2991) : narrowCut g%16384=6573 := by
  have split := Nat.mod_add_div g 8192
  rw [branch] at split
  have step : 2*3^107*(8192*(g/8192))=16384*(3^107*(g/8192)) := by
    rw [show (16384 : Nat)=2*8192 by decide]
    ac_rfl
  rw [narrowCut,←split,Nat.mul_add,←Nat.add_assoc,step,Nat.add_mod,Nat.mul_mod]
  simp only [Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]

private theorem firstBounds {N V Q : Nat}
    (low : 8*N<V) (high : V<9*N) (book : 8*Q=3*V+1) : 3*N<Q ∧ Q<4*N+1 ∧ Q<V := by
  omega

private theorem twosOneFacts {X L : Nat} (live : 8≤X) (book : 32*L=27*X+37) :
    L<X ∧ L%9=2 := by omega

private theorem firstPhase {V Q : Nat} (phase : V%9=2) (book : 8*Q=3*V+1) :
    Q%9=2 := by omega

private theorem aboveTwice {N Q P : Nat} (low : 3*N<Q) (book : 32*P=27*Q+37) :
    2*N<P := by omega

private theorem aboveOrigin {N P U : Nat} (low : 2*N<P) (book : 32*U=27*P+37) :
    N≤U := by omega

private theorem firstWindow {N Q : Nat} (large : 32≤N) (qLow : 3*N<Q) (qHigh : Q<4*N+1) :
    N≤Q ∧ Q<8*N ∧ 8≤Q := by omega

private theorem secondLive {N P : Nat} (large : 32≤N) (pLow : 2*N<P) :
    N≤P ∧ 8≤P := by omega

/-- The two genuine B8 readmissions have decreasing rank for the same N. -/
theorem ranks {N V Q P U : Nat} (large : 32≤N) (low : 8*N<V) (high : V<9*N)
    (vPhase : V%9=2) (qo : Q%2=1) (po : P%2=1) (uo : U%2=1)
    (one : 8*Q=3*V+1) (two : 32*P=27*Q+37) (three : 32*U=27*P+37) :
    Admitted N Q ∧ Admitted N P ∧ Admitted N U ∧
      U<P ∧ P<Q ∧ Q<V ∧ U-N<P-N ∧ P-N<Q-N := by
  obtain ⟨qLow,qHigh,qBelow⟩ := firstBounds low high one
  have qPhase := firstPhase vPhase one
  have pLow := aboveTwice qLow two
  have uLow := aboveOrigin pLow three
  obtain ⟨nq,qWidth,qLive⟩ := firstWindow large qLow qHigh
  obtain ⟨np,pLive⟩ := secondLive large pLow
  obtain ⟨pq,pPhase⟩ := twosOneFacts qLive two
  obtain ⟨up,uPhase⟩ := twosOneFacts pLive three
  have pWidth := Nat.lt_trans pq qWidth
  have qGuard : Admitted N Q := ⟨nq,qWidth,qo,qPhase⟩
  have pGuard : Admitted N P := ⟨np,pWidth,po,pPhase⟩
  have uGuard : Admitted N U := ⟨uLow,Nat.lt_trans up pWidth,uo,uPhase⟩
  exact ⟨qGuard,pGuard,uGuard,up,pq,qBelow,
    Nat.sub_lt_sub_right uLow up,Nat.sub_lt_sub_right np pq⟩

/-- The actual word (3,2,2,1,2,2,1) supplies separate local segments and
three absolute books. The original history to V is a caller premise. -/
theorem twoB8Returns {N V j S B : Nat} (large : 32≤N) (low : 8*N<V) (high : V<9*N)
    (vPhase : V%9=2) (phase : V%16384=6573) (origin : Segment N V j S B) :
    ∃ Q P U, Segment V Q 1 3 1 ∧ Segment Q P 3 5 37 ∧ Segment P U 3 5 37 ∧
      Segment N Q (j+1) (S+3) (3*B+2^S) ∧
      Segment N P (j+4) (S+8) (81*B+2^S*323) ∧
      Segment N U (j+7) (S+13) (2187*B+2^S*18193) ∧
      Admitted N Q ∧ Admitted N P ∧ Admitted N U ∧
      U<P ∧ P<Q ∧ Q<V ∧ U-N<P-N ∧ P-N<Q-N := by
  let k := V/16384
  let Q := 2465+6144*k
  let P := 2081+5184*k
  let U := 1757+4374*k
  have split : V=6573+16384*k := by
    have eq := Nat.mod_add_div V 16384
    rw [phase] at eq
    exact eq.symm
  have b1 : 8*Q=3*V+1 := by rw [split]; dsimp only [Q]; omega
  have b2 : 32*P=27*Q+37 := by dsimp only [P,Q]; omega
  have b3 : 32*U=27*P+37 := by dsimp only [U,P]; omega
  have vo : V%2=1 := by rw [split]; omega
  have qo : Q%2=1 := by dsimp only [Q]; omega
  have po : P%2=1 := by dsimp only [P]; omega
  have uo : U%2=1 := by dsimp only [U]; omega
  have qp : 0<Q := by dsimp only [Q]; omega
  have pp : 0<P := by dsimp only [P]; omega
  have up : 0<U := by dsimp only [U]; omega
  have vq : Segment V Q 1 3 1 :=
    compile_word [3] (by omega) vo qp qo (by simp [ValWord]) b1
  have qP : Segment Q P 3 5 37 :=
    compile_word [2,2,1] qp qo pp po (by simp [ValWord]) b2
  have pU : Segment P U 3 5 37 :=
    compile_word [2,2,1] pp po up uo (by simp [ValWord]) b3
  have vP : Segment V P 4 8 323 := compose vq qP
  have vU : Segment V U 7 13 18193 := compose vP pU
  refine ⟨Q,P,U,vq,qP,pU,?_,compose origin vP,compose origin vU,
    ranks large low high vPhase qo po uo b1 b2 b3⟩
  simpa only [Nat.mul_one] using compose origin vq

end CollatzCharacterBridge.Front4bOverrunTwoB8
