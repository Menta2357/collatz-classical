import MinYNeighborRouterPlus
import MinYSignedCarry
namespace MinYRec167ParityEscape
open MinYWeight1075 MinYNeighborTransition MinYNeighborSignedReturn MinYSignedCarry
open MinYNeighborRouter MinYNeighborRouterFlip
set_option maxHeartbeats 150000
theorem pathL (w : Nat) : iter 7 (113+128*w)=8+9*w := by
  have S0 : F (113+128*w)=170+192*w := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (170+192*w)=85+96*w := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (85+96*w)=128+144*w := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (128+144*w)=64+72*w := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (64+72*w)=32+36*w := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (32+36*w)=16+18*w := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (16+18*w)=8+9*w := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6]
theorem pathR (w : Nat) : iter 7 (3050+3456*w)=215+243*w := by
  have S0 : F (3050+3456*w)=1525+1728*w := by unfold F; rw [if_pos (by omega)]; omega
  have S1 : F (1525+1728*w)=2288+2592*w := by unfold F; rw [if_neg (by omega)]; omega
  have S2 : F (2288+2592*w)=1144+1296*w := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (1144+1296*w)=572+648*w := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (572+648*w)=286+324*w := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (286+324*w)=143+162*w := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (143+162*w)=215+243*w := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6]
theorem pathFourL (w : Nat) : iter 6 (49+64*w)=7+9*w := by
  have S0 : F (49+64*w)=74+96*w := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (74+96*w)=37+48*w := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (37+48*w)=56+72*w := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (56+72*w)=28+36*w := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (28+36*w)=14+18*w := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (14+18*w)=7+9*w := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]
theorem pathFourR (w : Nat) : iter 6 (3968+5184*w)=62+81*w := by
  have S0 : F (3968+5184*w)=1984+2592*w := by unfold F; rw [if_pos (by omega)]; omega
  have S1 : F (1984+2592*w)=992+1296*w := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (992+1296*w)=496+648*w := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (496+648*w)=248+324*w := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (248+324*w)=124+162*w := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (124+162*w)=62+81*w := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]

theorem descend27 (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (k : Nat) :
    SignedPower C 3 (113+128*k) ↔ SignedPower C 3 (8+9*k) := by
  unfold SignedPower
  change (C (113+128*k) → C (27*(113+128*k)-1)) ↔ (C (8+9*k) → C (27*(8+9*k)-1))
  rw [←shift C I 7 (113+128*k),pathL,
      show 27*(113+128*k)-1=3050+3456*k by omega,
      ←shift C I 7 (3050+3456*k),pathR,
      show 27*(8+9*k)-1=215+243*k by omega]
theorem macroFour (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (w : Nat) :
    SignedPower C 4 (49+64*w) ↔ Signed C (7+9*w) := by
  unfold SignedPower Signed
  change (C (49+64*w) → C (81*(49+64*w)-1)) ↔ (C (7+9*w) → C (9*(7+9*w)-1))
  rw [←shift C I 6 (49+64*w),pathFourL,
      show 81*(49+64*w)-1=3968+5184*w by omega,
      ←shift C I 6 (3968+5184*w),pathFourR,
      show 9*(7+9*w)-1=62+81*w by omega]
theorem escape (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (k w : Nat)
    (E : 8+9*k=2*(49+64*w)) : SignedPower C 3 (113+128*k) ↔ Signed C (7+9*w) := by
  rw [descend27 C I k,E]
  exact (signedEven C I 3 (49+64*w) (by omega)).trans (macroFour C I w)
theorem close (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (k w : Nat)
    (E : 8+9*k=2*(49+64*w)) (P : MinYNeighborRouterReverse.Route3 (.signed (7+9*w))) :
    C (113+128*k) ↔ C (27*(113+128*k)-1) := by
  classical
  have B := MinYNeighborRouterReverse.routeSound C I P
  change Signed C (7+9*w) ∧ Signed (fun n=>¬C n) (7+9*w) at B
  have A := (escape C I k w E).mpr B.1
  have N := (escape (fun n=>¬C n) (fun n=>not_congr (I n)) k w E).mpr B.2
  change (C (113+128*k) → C (27*(113+128*k)-1)) at A
  change (¬C (113+128*k) → ¬C (27*(113+128*k)-1)) at N
  exact ⟨A,fun y=>Classical.byContradiction (fun nx=>N nx y)⟩
theorem notOldSeed (k w : Nat) (E : 8+9*k=2*(49+64*w)) : k%2=0 := by omega
end MinYRec167ParityEscape
