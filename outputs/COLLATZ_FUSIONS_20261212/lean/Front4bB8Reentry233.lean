import Front4bB8Debt
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.Front4bB8Reentry233

open StagedCylinder (Segment compose)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open A2CertifiedLanding (Descended)
open Front4bB8Debt (Admitted)

def endpoint (Z : Nat) : Nat := 54*(Z/512)+29

/-- In the required phase the stated word is physical and its endpoint
    has the ternary residue required by the B8 debt register. -/
theorem physical_suffix {Z : Nat} (positive : 0<Z) (phase : Z%512=273) :
    0<endpoint Z ∧ endpoint Z%2=1 ∧ endpoint Z%9=2 ∧
      Segment Z (endpoint Z) 3 8 53 := by
  have split : Z=512*(Z/512)+273 := by
    simpa only [phase, Nat.add_comm] using (Nat.mod_add_div Z 512).symm
  have oddZ : Z%2=1 := by
    rw [split,Nat.add_mod,Nat.mul_mod]
    simp
  have qPos : 0<endpoint Z :=
    Nat.lt_of_lt_of_le (by decide : 0<29) (Nat.le_add_left _ _)
  have qOdd : endpoint Z%2=1 := by rw [endpoint,Nat.add_mod,Nat.mul_mod]; simp
  have qPhase : endpoint Z%9=2 := by rw [endpoint,Nat.add_mod,Nat.mul_mod]; simp
  have book : 256*endpoint Z=27*Z+53 := calc
    _ = 27*(512*(Z/512)+273)+53 := by
      simp only [endpoint,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]
    _ = _ := by rw [← split]
  exact ⟨qPos,qOdd,qPhase,
    compile_word [2,3,3] positive oddZ qPos qOdd (by simp [ValWord]) book⟩

/-- The history retains its original seed. The height bound either
    gives strict descent or establishes all B8 admission predicates. -/
theorem reentry_or_descended {N Z j S B : Nat} (origin : Segment N Z j S B)
    (positive : 0<Z) (phase : Z%512=273) (budget : 27*Z+53<2048*N) :
    Descended N ∨ (Admitted N (endpoint Z) ∧
      Segment N (endpoint Z) (j+3) (S+8) (27*B+2^S*53)) := by
  obtain ⟨qPos,qOdd,qPhase,tail⟩ := physical_suffix positive phase
  have book : 256*endpoint Z=27*Z+53 := tail.book
  have qCap : endpoint Z<8*N := by
    apply Nat.lt_of_mul_lt_mul_left (a := 256)
    rw [book]
    simpa only [← Nat.mul_assoc,Nat.reduceMul] using budget
  have full : Segment N (endpoint Z) (j+3) (S+8) (27*B+2^S*53) := compose origin tail
  by_cases below : endpoint Z<N
  · exact Or.inl ⟨endpoint Z,j+3,S+8,27*B+2^S*53,qPos,qOdd,below,full⟩
  · exact Or.inr ⟨⟨Nat.le_of_not_gt below,qCap,qOdd,qPhase⟩,full⟩

/-- The prior pivot is part of the same physical history. Its strict
    height comparison uses the separate bound (8N<P). -/
theorem reentry_below_pivot {N P Z j S B k d C : Nat}
    (origin : Segment N P j S B) (connector : Segment P Z k d C)
    (pivot : 8*N<P) (positive : 0<Z) (phase : Z%512=273)
    (budget : 27*Z+53<2048*N) :
    Descended N ∨ (Admitted N (endpoint Z) ∧ endpoint Z<P ∧
      Segment N (endpoint Z) (j+k+3) (S+d+8)
        (27*(3^k*B+2^S*C)+2^(S+d)*53)) := by
  rcases reentry_or_descended (compose origin connector) positive phase budget with down | back
  · exact Or.inl down
  · exact Or.inr ⟨back.1,Nat.lt_trans back.1.2.1 pivot,back.2⟩

end CollatzCharacterBridge.Front4bB8Reentry233
