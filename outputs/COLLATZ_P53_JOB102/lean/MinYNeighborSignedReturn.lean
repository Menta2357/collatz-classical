import MinYNeighborReverseRun
namespace MinYNeighborSignedReturn
open MinYWeight1075 MinYNeighborTransition
def Signed (C : Nat → Prop) (q : Nat) : Prop := C q → C (9*q-1)
def Signed3 (C : Nat → Prop) (q : Nat) : Prop := C q → C (3*q-1)

theorem neighborStep (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (k : Nat) :
    Neighbor C (4*k+3) ↔ Signed C (k+1) := by
  unfold Neighbor Signed
  rw [show 4*k+3+1=4*k+4 by omega,←shift C I 2 (4*k+4),step3L,
      ←shift C I 2 (4*k+3),step3R]
  simp only [Nat.one_mul]
  rw [show 9*(k+1)-1=9*k+8 by omega]

theorem signedStep (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (k : Nat) :
    Signed C (4*k+1) ↔ Signed3 C (3*k+1) := by
  have E : F (9*(4*k+1)-1)=18*k+4 := by unfold F; rw [if_pos (by omega)]; omega
  have H : F (18*k+4)=9*k+2 := by unfold F; rw [if_pos (by omega)]; omega
  unfold Signed Signed3
  rw [←shift C I 2 (4*k+1),step0L,←I (9*(4*k+1)-1),E,←I (18*k+4),H]
  rw [show 3*(3*k+1)-1=9*k+2 by omega]

theorem signed3Odd (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (s : Nat) :
    Signed3 C (2*s+1) ↔ Neighbor C (3*s+1) := by
  have E : F (2*s+1)=3*s+2 := by unfold F; rw [if_neg (by omega)]; omega
  have H : F (3*(2*s+1)-1)=3*s+1 := by unfold F; rw [if_pos (by omega)]; omega
  unfold Signed3 Neighbor
  rw [←I (2*s+1),E,←I (3*(2*s+1)-1),H,show 3*s+1+1=3*s+2 by omega]

theorem signed3Even (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (s : Nat) (S : 0<s) :
    Signed3 C (2*s) ↔ Signed C s := by
  have E : F (2*s)=s := by unfold F; rw [if_pos (by omega)]; omega
  have H : F (3*(2*s)-1)=9*s-1 := by unfold F; rw [if_neg (by omega)]; omega
  unfold Signed3 Signed
  rw [←I (2*s),E,←I (3*(2*s)-1),H]

theorem backNeighbor (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (s : Nat) :
    Signed C (8*s+1) ↔ Neighbor C (9*s+1) := by
  have K := signedStep C I (2*s)
  rw [show 4*(2*s)+1=8*s+1 by omega,show 3*(2*s)+1=2*(3*s)+1 by omega] at K
  have H := signed3Odd C I (3*s)
  rw [show 3*(3*s)+1=9*s+1 by omega] at H
  exact K.trans H

theorem backSigned (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (s : Nat) :
    (Signed C (8*s+5) ↔ Signed C (3*s+2)) ∧ 3*s+2<8*s+5 := by
  have K := signedStep C I (2*s+1)
  rw [show 4*(2*s+1)+1=8*s+5 by omega,show 3*(2*s+1)+1=2*(3*s+2) by omega] at K
  exact ⟨K.trans (signed3Even C I _ (by omega)),by omega⟩

theorem neighborReturn (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (s : Nat) :
    (Neighbor C (32*s+3) ↔ Neighbor C (9*s+1)) ∧ 9*s+1<32*s+3 := by
  have K := neighborStep C I (8*s)
  rw [show 4*(8*s)+3=32*s+3 by omega] at K
  exact ⟨K.trans (backNeighbor C I s),by omega⟩

-- A common potential on the two states, not the historical rank.
def potN (n : Nat) : Nat := 3*n+1
def potS (q : Nat) : Nat := 3*(3*q)+0
theorem switchDown (k : Nat) : potS (k+1)<potN (4*k+3) := by
  unfold potS potN; omega
-- The backward switch on q=8s+1 also decreases this potential.
theorem returnDown (s : Nat) : potN (9*s+1)<potS (8*s+1) := by
  unfold potS potN; omega
end MinYNeighborSignedReturn
