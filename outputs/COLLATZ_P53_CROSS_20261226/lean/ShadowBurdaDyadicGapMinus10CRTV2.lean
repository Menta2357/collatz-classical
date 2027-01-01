import ShadowBurdaDyadicGapMinus10Catalog
namespace ShadowBurdaDyadicGapMinus10CRTV2
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaDyadicAdjacent
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
private theorem pow3odd (h : Nat) : (3^h)%2=1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
theorem parametric (f : Prog) (k h : Nat) (D : f.d=2^k) (A : f.a<f.d) :
    ∃ w0, w0<2^(2*h+k) ∧ ∀ v : Nat, ∃ b s : Nat,
      3*(w0+2^(2*h+k)*v)+2=4^h*b ∧ 3^(h+1)*b=f.at s := by
  let d := f.d
  let M := (2:Nat)^(2*h+k)
  have dp : 0<d := by dsimp [d]; rw [D]; exact Nat.pow_pos (by decide)
  have MF : M=4^h*d := by
    unfold M d
    rw [D,Nat.pow_add,Nat.pow_mul]
  obtain ⟨b0,bl,E⟩ := DyadicSelector.existsAffine 0 (3^(h+1)) f.a k (pow3odd _)
  have bl' : b0<d := by dsimp [d]; rw [D]; exact bl
  have B : (3^(h+1)*b0)%d=f.a := by
    dsimp [d]
    rw [D]
    simpa [Nat.mod_eq_of_lt (by rwa [←D] : f.a<2^k)] using E
  obtain ⟨w0,wl,W⟩ := DyadicSelector.existsAffine 2 3 (4^h*b0) (2*h+k) (by decide)
  have lt : 4^h*b0<M := by rw [MF]; exact Nat.mul_lt_mul_of_pos_left bl' (Nat.pow_pos (by decide))
  have C : (3*w0+2)%M=4^h*b0 := by
    unfold M at *
    rw [Nat.add_comm]
    exact W.trans (Nat.mod_eq_of_lt lt)
  refine ⟨w0,wl,?_⟩
  intro v
  let x:=3*(w0+M*v)+2
  have R : x%M=4^h*b0 := by
    unfold x
    rw [show 3*(w0+M*v)+2=3*w0+2+M*(3*v) by rw [Nat.mul_add]; ac_rfl,
      Nat.add_mul_mod_self_left,C]
  have F := Nat.mod_add_div x M
  rw [R] at F
  let b:=b0+d*(x/M)
  have Eb : x=4^h*b := by
    calc
      x=4^h*b0+M*(x/M) := F.symm
      _=4^h*b0+(4^h*d)*(x/M) := congrArg (fun m => 4^h*b0+m*(x/M)) MF
      _=4^h*b := by simp only [b,Nat.mul_add,Nat.mul_assoc]
  have Q : (3^(h+1)*b)%d=f.a := by
    unfold b
    rw [show 3^(h+1)*(b0+d*(x/M))=3^(h+1)*b0+d*(3^(h+1)*(x/M)) by rw [Nat.mul_add]; ac_rfl,
      Nat.add_mul_mod_self_left,B]
  let s:=3^(h+1)*b/d
  have G := Nat.mod_add_div (3^(h+1)*b) d
  rw [Q] at G
  exact ⟨b,s,Eb,G.symm⟩
end ShadowBurdaDyadicGapMinus10CRTV2
