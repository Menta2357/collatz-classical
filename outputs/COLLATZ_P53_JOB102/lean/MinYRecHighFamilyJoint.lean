import MinYRecHighFamily
namespace MinYRecHighFamilyJoint
open WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
def l : Prog := ⟨1234128417990904531616226886918012878737051899225184897510214011,1234128417990904531616226886918012878737051899225184897511456768⟩
def r : Prog := ⟨145557834293068928043467566190278008218249525830565939618420,145557834293068928043467566190278008218249525830565939618481⟩
theorem run208 : run l 208=some r := by decide +kernel
theorem cross (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (n : Nat) (P : 0<n) :
    C (1234128417990904531616226886918012878737051899225184897511456768*n-1242757) ↔ C (145557834293068928043467566190278008218249525830565939618481*n-61) := by
  have H := runSound C I (n-1) 208 l r run208
  have E : l.at (n-1)=1234128417990904531616226886918012878737051899225184897511456768*n-1242757 := by simp only [l,Prog.at];omega
  have Q : r.at (n-1)=145557834293068928043467566190278008218249525830565939618481*n-61 := by simp only [r,Prog.at];omega
  rwa [E,Q] at H
theorem neg10 (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (n : Nat) (P : 2≤n) :
    C (8*n-10) ↔ C (9*n-10) := by
  have A : F (8*n-10)=4*n-5 := by unfold F;rw [if_pos (by omega : (8*n-10)%2=0)];omega
  have B : F (4*n-5)=6*n-7 := by unfold F;rw [if_neg (by omega : (4*n-5)%2≠0)];omega
  have D : F (6*n-7)=9*n-10 := by unfold F;rw [if_neg (by omega : (6*n-7)%2≠0)];omega
  have H:=I (8*n-10);have K:=I (4*n-5);have Q:=I (6*n-7)
  rw [A] at H
  rw [B] at K
  rw [D] at Q
  exact H.symm.trans (K.symm.trans Q.symm)
theorem repeat10 (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (b t : Nat) (P : 10≤t) :
    C (8^b*t-10) ↔ C (9^b*t-10) := by
  induction b generalizing t with
  | zero => simp
  | succ b ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    have N : 0<8^b := Nat.pow_pos (by decide)
    have G : 2≤8^b*t := by
      have K:=Nat.mul_le_mul_right t (show 1≤8^b by omega)
      omega
    have H:=neg10 C I (8^b*t) G
    rw [show 9*(8^b*t)=8^b*(9*t) by ac_rfl] at H
    have K:=ih (9*t) (by omega)
    rw [show 9^b*(9*t)=9^(b+1)*t by rw [←Nat.mul_assoc,Nat.pow_succ]] at K
    exact H.trans K
end MinYRecHighFamilyJoint
