import Base0Regional574

namespace Base0Second620
open CollatzCharacterBridge CoberturaV4Kernel TerrasClock Base0Regional574

def t (j : Nat) := 620 + 2^31*j
def idx (j : Nat) := 81653 + 282429536481*j

theorem labelled {w a n : Nat} (ih : IH w) (ha : a<w)
    (price : 171*(X a+1)<w) (hit : orbit (Y w) n=Y a) : C (Y w) := by
  have hx := NexoRegion.converges_of_le ih (X a) (by unfold X CoberturaInverted.X; omega) (Nat.le_of_lt price)
  apply (CoberturaInverted.converges_shift _ n).mp
  rw [hit]
  exact ih a ha hx

def word (x : Nat) : Nat → String
  | 0 => ""
  | n+1 => (word x n).push (if orbit x n % 2=0 then 'E' else 'O')

theorem wordCylinder (x n : Nat) : ∀ q, word (x+2^n*q) n=word x n := by
  induction n with
  | zero => intro q; rfl
  | succ n ih =>
    intro q
    rw [Nat.pow_succ,Nat.mul_assoc]
    simp only [word,ih,(CoberturaInverted.cylinder x n (2*q)).1]
    have e : 3^oddCount x n*(2*q)=2*(3^oddCount x n*q) := by ac_rfl
    rw [e,show (orbit x n+2*(3^oddCount x n*q))%2=orbit x n%2 by omega]

set_option maxRecDepth 8192 in
theorem book (j : Nat) : orbit (Y (w (t j))) 44=Y (idx j) ∧
    oddCount (Y (w (t j))) 44=22 ∧ additive (Y (w (t j))) 44=126007156334744 ∧
    word (Y (w (t j))) 44="EEEOEEEEOOOEEOEOOEOOEOOEEEEEEOOOOOOOOEEEOOEO" := by
  have e : Y (w (t j))=1235920808+2^44*(243*j) := by unfold Y CoberturaInverted.Y w t; omega
  rw [e,wordCylinder]
  obtain ⟨a,b,c⟩ := CoberturaInverted.cylinder 1235920808 44 (243*j)
  rw [a,b,c]
  constructor
  · change 2204651+31381059609*(243*j)=27*(81653+282429536481*j)+20
    omega
  · decide +kernel

theorem margin (j : Nat) : X (idx j)=244961+847288609443*j ∧
    w (t j)=171*(X (idx j)+1)+3886342+13443322184991*j ∧ idx j<w (t j) := by
  unfold X CoberturaInverted.X idx w t
  omega

theorem outside (j : Nat) : covered (t j%1024)=false := by
  rw [show t j%1024=620 by unfold t; omega]
  decide +kernel

theorem horizon (j i : Nat) (hi : i≤10) :
    w (t j) ≤ 171*(orbit (B (t j)) i+1) := by
  have bounds : ∀ k : Fin 11, w 620 ≤ 171*((coeff 620 k.val).base+1) ∧
      73728*1024 ≤ 171*(coeff 620 k.val).slope := by decide +kernel
  obtain ⟨base,slope⟩ := bounds ⟨i,by omega⟩
  let z := 2097152*j
  have e : t j=620+1024*z := by unfold t z; omega
  rw [e,affine_sound 620 z i hi]
  have hs := Nat.mul_le_mul_right z slope
  simp only [Nat.mul_assoc] at hs
  unfold w at base ⊢
  unfold Affine.eval
  dsimp only at base hs
  dsimp only [z] at hs ⊢
  simp only [Nat.mul_assoc] at hs ⊢
  omega

theorem regional (j : Nat) (ih : IH (w (t j))) : C (Y (w (t j))) :=
  labelled ih (margin j).2.2 (by have := (margin j).2.1; omega) (book j).1

end Base0Second620
