import MinYRecUniformRankMask
namespace MinYRecUniformRankMask
open WMinReturn911 WMinPhysicalReuseCore MinYRecDoubleAdmission MinYRecUniformAdmission
def bad20 : List (Nat×Nat) := [(463856467968,342289),(143327232,105),(463856467968,2053),(1020031160299843366158336,2065),(463856467968,2065),(880602513408,3921),(4760622968832,21201),(5015306502144,22335),(5283615080448,23529),(196608,113749),(196608,15445),(221184,198045),(221184,187677),(221184,170397),(221184,133533),(221184,40221),(221184,15801),(221184,14073),(294912,17403),(1769472,52219)]
theorem avoids20 (p : Prog) (h : bad20.all (chk p)=true) (w m r : Nat)
    (mem : (m,r) ∈ bad20) : p.at w % m ≠ r := by
  intro E
  let g := Nat.gcd p.d m
  have H := of_decide_eq_true (List.all_eq_true.mp h (m,r) mem : chk p (m,r)=true)
  change p.a%g≠r%g at H
  have Z : p.d%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have D : g ∣ m := Nat.gcd_dvd_right _ _
  have K : (p.at w)%g=r%g := by
    rw [←E,Nat.mod_mod_of_dvd _ D]
  unfold Prog.at at K
  rw [Nat.add_mod,Nat.mul_mod,Z,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at K
  exact H K
theorem safeA20 : bad20.all (chk pA)=true := by decide +kernel
theorem safeB20 : bad20.all (chk pB)=true := by decide +kernel
theorem Aavoid20 {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) (m r : Nat) (M : (m,r)∈bad20) : A n u%m≠r := by
  have H:=Ares E
  have Z : A n u=pA.at (A n u/55296) := by simp only [pA,Prog.at];omega
  rw [Z]
  exact avoids20 pA safeA20 _ m r M
theorem Bavoid20 {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) (m r : Nat) (M : (m,r)∈bad20) : B n u%m≠r := by
  have H:=Bres E
  have Z : B n u=pB.at (B n u/55296) := by simp only [pB,Prog.at];omega
  rw [Z]
  exact avoids20 pB safeB20 _ m r M
end MinYRecUniformRankMask
