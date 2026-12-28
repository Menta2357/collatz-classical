import MinYRecUniformAdmission
namespace MinYRecUniformRankMask
open WMinReturn911 WMinPhysicalReuseCore MinYRecDoubleAdmission MinYRecUniformAdmission MinYWeightSupport
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
def pA : Prog := ⟨24019,55296⟩
def pB : Prog := ⟨55293,55296⟩
theorem Ares {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) : A n u%55296=24019 := by
  rw [Aeq E,Nat.add_mod,Nat.mul_mod]
  rw [show 125257251407288999761631882707%55296=24019 by decide,
      show 1505541200683944040244705230848%55296=0 by decide]
  simp
theorem Bres {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) : B n u%55296=55293 := Bphase n u (uPos E)
theorem safeA : bad.all (chk pA)=true := by decide +kernel
theorem safeB : bad.all (chk pB)=true := by decide +kernel
theorem Aavoid {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) (m r : Nat) (M : (m,r)∈bad) : A n u%m≠r := by
  have H:=Ares E
  have Z : A n u=pA.at (A n u/55296) := by simp only [pA,Prog.at];omega
  rw [Z]
  exact avoids pA safeA _ m r M
theorem Bavoid {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) (m r : Nat) (M : (m,r)∈bad) : B n u%m≠r := by
  have H:=Bres E
  have Z : B n u=pB.at (B n u/55296) := by simp only [pB,Prog.at];omega
  rw [Z]
  exact avoids pB safeB _ m r M
theorem Aweight {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) : wt (A n u) sectors=1 := by
  have H:=Aphase n u (uPos E)
  apply weightOne
  · omega
  · omega
  · simp only [excluded,List.mem_cons,List.mem_nil_iff,or_false];omega
theorem Bweight {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) : wt (B n u) sectors=1 := by
  have H : B n u%2048=2045 := by
    have H:=Bres E
    have Z:=Nat.mod_mod_of_dvd (B n u) (show 2048∣55296 by decide)
    rw [H] at Z
    exact Z.symm
  apply weightOne
  · omega
  · omega
  · simp only [excluded,List.mem_cons,List.mem_nil_iff,or_false];omega
theorem Arank {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) : 4096*(wt (A n u) sectors*(2*A n u+1))<729*(2*orig w+1) := by
  rw [Aweight E,Nat.one_mul,Aeq E]
  unfold orig
  omega
theorem Brank {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) : 4096*(wt (B n u) sectors*(2*B n u+1))<729*(2*orig w+1) := by
  rw [Bweight E,Nat.one_mul]
  have H:=Bscaled E
  have K : 2^187*(B n u+3) ≤ 2^187*(16*(x w+2)) := by
    rw [H]
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  have D : B n u+3 ≤ 16*(x w+2) := Nat.le_of_mul_le_mul_left K (by decide)
  clear K H
  unfold x at D
  unfold orig
  omega
end MinYRecUniformRankMask
