import ShadowBurdaDyadicSignedBridge19AdaptiveFamilies
namespace ShadowBurdaDyadicSignedBridge19AdaptiveDistinct
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicSignedBridge19AdaptiveChoiceV2 ShadowBurdaDyadicSignedOddRunUniformV2
open ShadowBurdaDyadicGapDisjoint (sameSep)
open ShadowBurdaDyadicQuadOddNegativeDisjointV2 (sameBase)
set_option maxHeartbeats 1000000
theorem residueExact (n k d b : Nat) (N : n=6 ∨ n=7) (D : 0<d)
    (U : 3^(H k)*b+1=2^(n-1)*c (19+k) d) :
    (3^(H k)*b)%8192=if n=6 then 8159 else 8127 := by
  have E : 2^(19+k)*d=8192*(2^(6+k)*d) := by
    rw [show 19+k=13+(6+k) by omega,Nat.pow_add,Nat.mul_assoc]
  have P : 0<2^(6+k)*d := Nat.mul_pos (Nat.pow_pos (by decide)) D
  unfold c at U
  rw [E] at U
  rcases N with rfl|rfl
  · rw [if_pos rfl]
    change 3^(H k)*b+1=32*(8192*(2^(6+k)*d)-1) at U
    omega
  · rw [if_neg (by decide : 7≠6)]
    change 3^(H k)*b+1=64*(8192*(2^(6+k)*d)-1) at U
    omega
theorem unique (r f : Row) (rm : r∈entries) (fm : f∈entries)
    (t s n n' k k' d d' b b' : Nat) (N : n=6 ∨ n=7) (N' : n'=6 ∨ n'=7)
    (D : 0<d) (D' : 0<d') (B : b%2=1) (B' : b'%2=1)
    (G : r.e.base.at t+1=2^r.sep*(1+2*(4^(H k)*b)))
    (G' : f.e.base.at s+1=2^f.sep*(1+2*(4^(H k')*b')))
    (U : 3^(H k)*b+1=2^(n-1)*c (19+k) d)
    (U' : 3^(H k')*b'+1=2^(n'-1)*c (19+k') d')
    (I : r.e.root.at t=f.e.root.at s) : r.e.root.a=f.e.root.a ∧ k=k' ∧ n=n' := by
  have P := List.all_eq_true.mp entryOK r rm
  have Q := List.all_eq_true.mp entryOK f fm
  simp only [Bool.and_eq_true] at P Q
  obtain ⟨_,rd,_,_,_⟩ := of_decide_eq_true P.1.2
  obtain ⟨_,fd,_,_,_⟩ := of_decide_eq_true Q.1.2
  have ea : r.e.root.a<2048 := by
    have X := ShadowBurdaGenericCheck.sound r.e.root.a P.2
    exact X.1.1
  have eb : f.e.root.a<2048 := by
    have X := ShadowBurdaGenericCheck.sound f.e.root.a Q.2
    exact X.1.1
  have phase : r.e.root.a=f.e.root.a := by
    unfold Prog.at at I
    rw [rd,fd] at I
    omega
  have R := sameBase r f rm fm t s I
  have S := sameSep r f rm fm t s I
  rw [G,G',←S] at R
  have Z := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) R
  have V : 4^(H k)*b=4^(H k')*b' := by omega
  obtain ⟨h,bb⟩ := ShadowBurdaDyadicEvenReturnFreshV2.unique4 (H k) (H k') b b' (by omega) (by omega) V
  have kk : k=k' := by unfold H at h; omega
  have A := residueExact n k d b N D U
  have A' := residueExact n' k' d' b' N' D' U'
  rw [kk,bb] at A
  refine ⟨phase,kk,?_⟩
  rcases N with rfl|rfl <;> rcases N' with rfl|rfl <;> simp at A A' ⊢ <;> omega
end ShadowBurdaDyadicSignedBridge19AdaptiveDistinct
