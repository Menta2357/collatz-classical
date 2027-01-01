import MinYRecHighInverse
namespace MinYRecHighFamily
open WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
def highY : Prog := ⟨894784853,905969664⟩
def highZ : Prog := ⟨80,81⟩
theorem highRun : run highY 25=some highZ := by decide +kernel
theorem highStep (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (n : Nat) (P : 0<n) :
    C (27*(33554432*n-414253)+20) ↔ C (81*n-1) := by
  have H := runSound C I (n-1) 25 highY highZ highRun
  have E : highY.at (n-1)=27*(33554432*n-414253)+20 := by simp only [highY,Prog.at];omega
  have Q : highZ.at (n-1)=81*n-1 := by simp only [highZ,Prog.at];omega
  rwa [E,Q] at H
theorem high (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (k u : Nat) (P : 0<u) :
    C (27*(2^(k+25)*u-414253)+20) ↔ C (3^(k+4)*u-1) := by
  have E : 2^(k+25)*u=33554432*(2^k*u) := by rw [Nat.pow_add];change 2^k*33554432*u=_;ac_rfl
  rw [E]
  have B := highStep C I (2^k*u) (Nat.mul_pos (Nat.pow_pos (by decide)) P)
  have H := MinYRecRupture.oddBlock C I k (81*u) (by omega)
  have Z : 81*(2^k*u)=2^k*(81*u) := by ac_rfl
  rw [Z] at B
  rw [show 3^k*(81*u)=3^(k+4)*u by rw [Nat.pow_add,show 3^4=81 by decide,Nat.mul_assoc]] at H
  exact B.trans H
def baseL : Prog := ⟨1770887431076115712379,1770887431076116955136⟩
def baseR : Prog := ⟨50031545098999673,50031545098999707⟩
theorem baseRun : run baseL 69=some baseR := by decide +kernel
theorem base (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (n : Nat) (P : 0<n) :
    C (1770887431076116955136*n-1242757) ↔ C (50031545098999707*n-34) := by
  have H:=runSound C I (n-1) 69 baseL baseR baseRun
  have E : baseL.at (n-1)=1770887431076116955136*n-1242757 := by simp only [baseL,Prog.at];omega
  have Q : baseR.at (n-1)=50031545098999707*n-34 := by simp only [baseR,Prog.at];omega
  rwa [E,Q] at H
def cycL : Prog := ⟨2014,2048⟩
def cycR : Prog := ⟨2153,2187⟩
theorem cycRun : run cycL 11=some cycR := by decide +kernel
theorem cyc (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (n : Nat) (P : 0<n) :
    C (2048*n-34) ↔ C (2187*n-34) := by
  have H:=runSound C I (n-1) 11 cycL cycR cycRun
  have E : cycL.at (n-1)=2048*n-34 := by simp only [cycL,Prog.at];omega
  have Q : cycR.at (n-1)=2187*n-34 := by simp only [cycR,Prog.at];omega
  rwa [E,Q] at H
theorem repeatCycle (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (b n : Nat) (P : 34≤n) :
    C (2048^b*n-34) ↔ C (2187^b*n-34) := by
  induction b generalizing n with
  | zero => simp
  | succ b ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    have K:=cyc C I (2048^b*n) (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
    have Z : 2187*(2048^b*n)=2048^b*(2187*n) := by ac_rfl
    rw [Z] at K
    have H:=ih (2187*n) (by omega)
    rw [show 2187^b*(2187*n)=2187^(b+1)*n by rw [←Nat.mul_assoc,Nat.pow_succ]] at H
    exact K.trans H
end MinYRecHighFamily
