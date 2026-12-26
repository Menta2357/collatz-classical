import FacundoSignedRationalGapZeroCRT
namespace FacundoSignedRationalGapZeroFamiliesV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open FacundoSignedRationalGapZeroNetV2 (Guard)
open FacundoSignedRationalGapZeroCRT (period)
set_option maxHeartbeats 500000
private theorem chooseTrit (e : Row) (em : e∈entries) (n0 l : Nat) :
    ∃ w : Nat, w<3 ∧ e.e.root.at (n0+2^l*w)%3=1 := by
  have R := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at R
  have de := (of_decide_eq_true R.1.2).2.1
  let d := 2048*2^l
  have mod : d%3=1 ∨ d%3=2 := by
    unfold d
    rw [Nat.mul_mod]
    rcases ShadowBurdaAdjacentCRTV3.pow2mod l with H|H <;> rw [H] <;> decide
  obtain ⟨w,hw,E⟩ := ShadowBurdaAdjacentCRTV3.trit (e.e.root.at n0) d mod
  have E' : e.e.root.at (n0+2^l*w)%3=1 := by
    have ex : e.e.root.at (n0+2^l*w)=e.e.root.at n0+d*w := by
      simp [Prog.at,de,d,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [ex,E]
  exact ⟨w,hw,E'⟩
theorem families (r : Row) (rm : r∈entries) (n : Nat) (N : n=4 ∨ n=5) :
    ∃ t0 : Nat, t0<2^(period r n) ∧
    (∀ w : Nat, let i:=r.e.root.at (t0+2^(period r n)*w)
        i%3≠2 → i%54≠9 → Guard i) ∧
    ∃ w : Nat, w<3 ∧ Guard (r.e.root.at (t0+2^(period r n)*w)) := by
  obtain ⟨t0,lt,F⟩ := FacundoSignedRationalGapZeroCRT.uniform r rm n N
  have U : ∀ w : Nat, let i:=r.e.root.at (t0+2^(period r n)*w)
        i%3≠2 → i%54≠9 → Guard i := by
    intro w
    dsimp only
    intro h3 h54
    obtain ⟨b,v,B,G,E⟩ := F w
    exact ⟨h3,h54,r,rm,_,n,b,v,rfl,N,B,G,E⟩
  obtain ⟨w,wl,E⟩ := chooseTrit r rm t0 (period r n)
  exact ⟨t0,lt,U,w,wl,U w (by omega) (by omega)⟩
theorem unique (r f : Row) (rm : r∈entries) (fm : f∈entries)
    (t s n n' b b' v v' : Nat) (N : n=4 ∨ n=5) (N' : n'=4 ∨ n'=5)
    (G : r.e.base.at t+1=2^r.sep*(1+2*(4^68*b)))
    (G' : f.e.base.at s+1=2^f.sep*(1+2*(4^68*b')))
    (U : 3^68*b+1=2^(n-1)*ShadowBurdaDyadicSignedOddRunUniformV2.c 34 (FacundoSignedRationalGapZero.dd v))
    (U' : 3^68*b'+1=2^(n'-1)*ShadowBurdaDyadicSignedOddRunUniformV2.c 34 (FacundoSignedRationalGapZero.dd v'))
    (I : r.e.root.at t=f.e.root.at s) : r.e.root.a=f.e.root.a ∧ n=n' := by
  have P := List.all_eq_true.mp entryOK r rm
  have Q := List.all_eq_true.mp entryOK f fm
  simp only [Bool.and_eq_true] at P Q
  obtain ⟨_,rd,_,_,_⟩ := of_decide_eq_true P.1.2
  obtain ⟨_,fd,_,_,_⟩ := of_decide_eq_true Q.1.2
  have ea := (ShadowBurdaGenericCheck.sound r.e.root.a P.2).1.1
  have eb := (ShadowBurdaGenericCheck.sound f.e.root.a Q.2).1.1
  have phase : r.e.root.a=f.e.root.a := by
    unfold Prog.at at I
    rw [rd,fd] at I
    omega
  have R := ShadowBurdaDyadicQuadOddNegativeDisjointV2.sameBase r f rm fm t s I
  have S := ShadowBurdaDyadicGapDisjoint.sameSep r f rm fm t s I
  rw [G,G',←S] at R
  have Z := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) R
  have V : 4^68*b=4^68*b' := Nat.eq_of_mul_eq_mul_left (by decide : 0<(2:Nat)) (Nat.add_left_cancel Z)
  have bb := Nat.eq_of_mul_eq_mul_left (by decide : 0<(4:Nat)^68) V
  have res (n u d : Nat) (N : n=4 ∨ n=5) (D : 0<d)
      (U : u+1=2^(n-1)*ShadowBurdaDyadicSignedOddRunUniformV2.c 34 d) :
      u%8192=if n=4 then 8183 else 8175 := by
    have E : 2^34*d=8192*(2^21*d) := by
      rw [show (34:Nat)=13+21 by decide,Nat.pow_add,Nat.mul_assoc]
    have P : 0<2^21*d := Nat.mul_pos (by decide) D
    unfold ShadowBurdaDyadicSignedOddRunUniformV2.c at U
    rw [E] at U
    rcases N with rfl|rfl
    · change u+1=8*(8192*(2^21*d)-1) at U
      rw [if_pos rfl]; omega
    · change u+1=16*(8192*(2^21*d)-1) at U
      rw [if_neg (by decide : 5≠4)]; omega
  have A := res n (3^68*b) _ N (by unfold FacundoSignedRationalGapZero.dd; omega) U
  have A' := res n' (3^68*b') _ N' (by unfold FacundoSignedRationalGapZero.dd; omega) U'
  rw [bb] at A
  refine ⟨phase,?_⟩
  rcases N with rfl|rfl <;> rcases N' with rfl|rfl
  · rfl
  · rw [if_pos rfl] at A
    rw [if_neg (by decide : 5≠4)] at A'
    exact False.elim ((by decide : 8183≠8175) (A.symm.trans A'))
  · rw [if_neg (by decide : 5≠4)] at A
    rw [if_pos rfl] at A'
    exact False.elim ((by decide : 8175≠8183) (A.symm.trans A'))
  · rfl
end FacundoSignedRationalGapZeroFamiliesV2
