import MinYRec167ParityEscape
namespace MinYRecCommonAdaptive
open MinYWeight1075 MinYNeighborTransition MinYNeighborSignedReturn MinYSignedCarry
theorem directed (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (k p h v : Nat)
    (E : 8+9*k=2*(49+64*(2+8*p))) (V : 0<v)
    (N : 27+81*p=4^h*v) (H : (3^h*v)%8=3) :
    C (113+128*k) → C (27*(113+128*k)-1) := by
  have B := MinYNeighborHeight.directHeight C I h v V H
  rw [←N,show 1+(27+81*p)=9*(3+9*p)+1 by omega] at B
  have S := (backNeighbor C I (3+9*p)).mpr B
  rw [show 8*(3+9*p)+1=7+9*(2+8*p) by omega] at S
  exact (MinYRec167ParityEscape.escape C I k (2+8*p) E).mpr S
theorem both (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (k p h v : Nat)
    (E : 8+9*k=2*(49+64*(2+8*p))) (V : 0<v)
    (N : 27+81*p=4^h*v) (H : (3^h*v)%8=3) :
    C (113+128*k) ↔ C (27*(113+128*k)-1) := by
  classical
  exact ⟨directed C I k p h v E V N H,
    fun x => Classical.byContradiction (fun nx => directed (fun n=>¬C n) (fun n=>not_congr (I n)) k p h v E V N H nx x)⟩
end MinYRecCommonAdaptive
