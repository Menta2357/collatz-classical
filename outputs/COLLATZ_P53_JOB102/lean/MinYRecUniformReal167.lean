import MinYRecUniformRankMask20
import MinYRecRuptureFlip
import MinYRecIngress167Link
namespace MinYRecUniformReal167
open WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore
open MinYRecUniformAdmission
set_option maxHeartbeats 200000
set_option maxRecDepth 15000
def y (w : Nat) := 3^17*x w-56498821
theorem pair (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) {w n u : Nat}
    (E : x w+2=3*(2^(200+3*n)*u))
    (TA : C (3*A n u+2) → C (27*A n u+20))
    (TB : C (3*B n u+2) → C (27*B n u+20)) : C (y w) → C (x w) := by
  have P:=uPos E
  have Z:=MinYRecRuptureFlip.both C I (22+n) (3*u) (by omega)
  have L : 2^(132+3*(22+n)+2)*(3*u)-2=x w := by
    rw [show 132+3*(22+n)+2=200+3*n by omega]
    have K : 2^(200+3*n)*(3*u)=3*(2^(200+3*n)*u) := by ac_rfl
    rw [K,←E]
    omega
  rw [L] at Z
  change (C (y w) → C (x w)) ↔ _ at Z
  have H := MinYRecHighFamilyUniform.uniform C I (4+n) u P TA TB
  have Q : 3^(86+2*(22+n))*(3*u)=3^(123+2*(4+n))*u := by
    rw [show 123+2*(4+n)=86+2*(22+n)+1 by omega,Nat.pow_succ]
    exact (Nat.mul_assoc _ _ _).symm
  have R : 3^(133+3*(22+n))*(3*u)=3^(188+3*(4+n))*u := by
    rw [show 188+3*(4+n)=133+3*(22+n)+1 by omega,Nat.pow_succ]
    exact (Nat.mul_assoc _ _ _).symm
  rw [Q,R] at Z
  exact Z.mpr H
def q (w : Nat) := 43619+524288*w
def uorig (w : Nat) := 182953218846+2199023255552*w
def s : Prog := ⟨148453038704935110828599221361,1784345126736526269919650643968⟩
def h : Prog := ⟨4008232045033247992372178976746,48177318421886209287830567387136⟩
def xP : Prog := ⟨179181935416158198969313,2153693963075557766310747⟩
def yP : Prog := ⟨23139584346298142648683456319198,278128389443693511257285776231761⟩
theorem sLink (w : Nat) : MinYRecIngress167Link.s.at (q w)=s.at w := by
  simp only [MinYRecIngress167Link.s,q,s,Prog.at,Nat.mul_add,Nat.mul_assoc];omega
theorem hLink (w : Nat) : MinYRecIngress167Link.hS.at (q w)=h.at w := by
  simp only [MinYRecIngress167Link.hS,q,h,Prog.at,Nat.mul_add,Nat.mul_assoc];omega
theorem uLink (w : Nat) : uorig w=1872670+4194304*q w := by unfold uorig q;omega
theorem sRun : run s 26=some xP := by decide +kernel
theorem hRun : run h 26=some yP := by decide +kernel
theorem xLink (w : Nat) : xP.at w=x w := rfl
theorem yLink (w : Nat) : yP.at w=y w := by
  simp only [yP,Prog.at,y,x]
  change 23139584346298142648683456319198+278128389443693511257285776231761*w=129140163*(179181935416158198969313+2153693963075557766310747*w)-56498821
  omega
theorem actual (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) {w n u : Nat}
    (E : x w+2=3*(2^(200+3*n)*u))
    (TA : C (3*A n u+2) → C (27*A n u+20))
    (TB : C (3*B n u+2) → C (27*B n u+20)) :
    C (3*MinYRecIngress167Link.Y (uorig w)-1) → C (MinYRecIngress167Link.Y (uorig w)) := by
  have P:=pair C I E TA TB
  have S:=runSound C I w 26 s xP sRun
  have H:=runSound C I w 26 h yP hRun
  rw [xLink] at S
  rw [yLink] at H
  rw [←sLink] at S
  rw [←hLink] at H
  have L:=runSound C I (q w) 18 MinYRecIngress167Link.l MinYRecIngress167Link.terminal MinYRecIngress167Link.lRun
  have L':=runSound C I (q w) 3 MinYRecIngress167Link.s MinYRecIngress167Link.terminal MinYRecIngress167Link.sRun
  have R:=runSound C I (q w) 15 MinYRecIngress167Link.r MinYRecIngress167Link.hS MinYRecIngress167Link.rRun
  rw [←MinYRecIngress167Link.yAt,←uLink] at L
  rw [←MinYRecIngress167Link.rAt,←uLink] at R
  exact fun H0 => L.mpr (L'.mp (S.mpr (P (H.mp (R.mp H0)))))
end MinYRecUniformReal167
