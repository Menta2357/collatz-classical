import TailEvenCleanMore
namespace TailEvenCleanRecurrence
open CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open TailEvenCleanDirect (BoundedClean Clean)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm
private theorem transport {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v)
    (hx : Converges x) : Converges y :=
  (pathConv right).mpr ((pathConv left).mp hx)

theorem firstAux (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤14285965*(2*(72+144*j)+1) → Transfer i) : Transfer (72+144*j) := by
  by_cases even : j%2=0
  · obtain ⟨n,rfl⟩ : ∃ n, j=2*n := ⟨j/2, by omega⟩
    rw [show 72+144*(2*n)=72+96*(3*n) by omega]
    apply TailEvenCleanDirect.transfer72_96
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  · obtain ⟨n,rfl⟩ : ∃ n, j=2*n+1 := ⟨j/2, by omega⟩
    rw [show 72+144*(2*n+1)=24+96*(2+3*n) by omega]
    apply TailEvenCleanDirect.transfer24_96
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))

theorem transfer96_192 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤758677860354*(2*(96+192*j)+1) → Transfer i) : Transfer (96+192*j) := by
  have p0 : Transfer (72+144*j) := by
    rw [show 72+144*j=72+144*(0+1*j) by omega]
    apply firstAux (0+1*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p1 : Transfer (775+1536*j) := pay _ (by unfold Clean;omega) (by omega)
  have p2 : Transfer (9304+18432*j) := by
    rw [show 9304+18432*j=88+96*(96+192*j) by omega]
    apply TailEvenCleanDirect.transfer88_96 (96+192*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p3 : Transfer (12405+24576*j) := pay _ (by unfold Clean;omega) (by omega)
  have p4 : Transfer (111651+221184*j) := pay _ (by unfold Clean;omega) (by omega)
  have p5 : Transfer (2679640+5308416*j) := by
    rw [show 2679640+5308416*j=88+96*(27912+55296*j) by omega]
    apply TailEvenCleanDirect.transfer88_96 (27912+55296*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p6 : Transfer (4521888+8957952*j) := by
    rw [show 4521888+8957952*j=672+768*(5887+11664*j) by omega]
    apply TailEvenCleanMore.transfer672_768 (5887+11664*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p7 : Transfer (6351732+12582912*j) := by
    rw [show 6351732+12582912*j=84+96*(66163+131072*j) by omega]
    apply TailEvenCleanDirect.transfer84_96 (66163+131072*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r96_192L0 j) (Base0Rank1_128.r96_192R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r96_192L1 j) (Base0Rank1_128.r96_192R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r96_192L2 j) (Base0Rank1_128.r96_192R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r96_192L3 j) (Base0Rank1_128.r96_192R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r96_192L4 j) (Base0Rank1_128.r96_192R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r96_192L5 j) (Base0Rank1_128.r96_192R5 j) h4)
  have h6 := p6 (transport (Base0Rank1_128.r96_192L6 j) (Base0Rank1_128.r96_192R6 j) h5)
  have h7 := p7 (transport (Base0Rank1_128.r96_192L7 j) (Base0Rank1_128.r96_192R7 j) h6)
  exact transport (Base0Rank1_128.r96_192L8 j) (Base0Rank1_128.r96_192R8 j) h7
theorem transfer576_1152 (j : Nat) (pay : ∀ i, Clean i → 2*i+1≤3136802777138763942336*(2*(576+1152*j)+1) → Transfer i) : Transfer (576+1152*j) := by
  have p0 : Transfer (432+864*j) := by
    rw [show 432+864*j=432+864*(0+1*j) by omega]
    apply TailEvenCleanMore.transfer432_864 (0+1*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p1 : Transfer (2307+4608*j) := pay _ (by unfold Clean;omega) (by omega)
  have p2 : Transfer (13845+27648*j) := pay _ (by unfold Clean;omega) (by omega)
  have p3 : Transfer (24609+49152*j) := pay _ (by unfold Clean;omega) (by omega)
  have p4 : Transfer (590632+1179648*j) := by
    rw [show 590632+1179648*j=40+96*(6152+12288*j) by omega]
    apply TailEvenCleanDirect.transfer40_96 (6152+12288*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p5 : Transfer (1453178853+2902376448*j) := pay _ (by unfold Clean;omega) (by omega)
  have p6 : Transfer (204353275+408146688*j) := pay _ (by unfold Clean;omega) (by omega)
  have p7 : Transfer (3269652411+6530347008*j) := pay _ (by unfold Clean;omega) (by omega)
  have p8 : Transfer (39235828939+78364164096*j) := pay _ (by unfold Clean;omega) (by omega)
  have p9 : Transfer (2383576608096+4760622968832*j) := by
    rw [show 2383576608096+4760622968832*j=96+192*(12414461500+24794911296*j) by omega]
    apply transfer96_192 (12414461500+24794911296*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  have p10 : Transfer (422791622847348+844424930131968*j) := by
    rw [show 422791622847348+844424930131968*j=84+96*(4404079404659+8796093022208*j) by omega]
    apply TailEvenCleanDirect.transfer84_96 (4404079404659+8796093022208*j)
    intro i odd bound
    exact pay i odd (Nat.le_trans bound (by omega))
  intro hx
  have h0 := p0 (transport (Base0Q12H3EvenBasesRest.r576_1152L0 j) (Base0Q12H3EvenBasesRest.r576_1152R0 j) hx)
  have h1 := p1 (transport (Base0Q12H3EvenBasesRest.r576_1152L1 j) (Base0Q12H3EvenBasesRest.r576_1152R1 j) h0)
  have h2 := p2 (transport (Base0Q12H3EvenBasesRest.r576_1152L2 j) (Base0Q12H3EvenBasesRest.r576_1152R2 j) h1)
  have h3 := p3 (transport (Base0Q12H3EvenBasesRest.r576_1152L3 j) (Base0Q12H3EvenBasesRest.r576_1152R3 j) h2)
  have h4 := p4 (transport (Base0Q12H3EvenBasesRest.r576_1152L4 j) (Base0Q12H3EvenBasesRest.r576_1152R4 j) h3)
  have h5 := p5 (transport (Base0Q12H3EvenBasesRest.r576_1152L5 j) (Base0Q12H3EvenBasesRest.r576_1152R5 j) h4)
  have h6 := p6 (transport (Base0Q12H3EvenBasesRest.r576_1152L6 j) (Base0Q12H3EvenBasesRest.r576_1152R6 j) h5)
  have h7 := p7 (transport (Base0Q12H3EvenBasesRest.r576_1152L7 j) (Base0Q12H3EvenBasesRest.r576_1152R7 j) h6)
  have h8 := p8 (transport (Base0Q12H3EvenBasesRest.r576_1152L8 j) (Base0Q12H3EvenBasesRest.r576_1152R8 j) h7)
  have h9 := p9 (transport (Base0Q12H3EvenBasesRest.r576_1152L9 j) (Base0Q12H3EvenBasesRest.r576_1152R9 j) h8)
  have h10 := p10 (transport (Base0Q12H3EvenBasesRest.r576_1152L10 j) (Base0Q12H3EvenBasesRest.r576_1152R10 j) h9)
  exact transport (Base0Q12H3EvenBasesRest.r576_1152L11 j) (Base0Q12H3EvenBasesRest.r576_1152R11 j) h10

def cap : Nat := 3136802777138763942336
theorem baseOdd (j : Nat) : BoundedClean cap (96+192*j) := by
  intro pay
  apply transfer96_192 j
  intro i odd b
  exact pay i odd (Nat.le_trans b (by unfold cap;omega))
theorem base192 (j : Nat) : BoundedClean cap (192+384*j) := by
  intro pay
  by_cases zero : j%3=0
  · have eq : 192+384*j=192+1152*(j/3) := by omega
    rw [eq]
    apply TailEvenCleanMore.transfer192_1152
    intro i odd b
    exact pay i odd (Nat.le_trans b (by unfold cap;omega))
  by_cases one : j%3=1
  · have eq : 192+384*j=576+1152*(j/3) := by omega
    rw [eq]
    apply transfer576_1152
    intro i odd b
    exact pay i odd (Nat.le_trans b (by unfold cap;omega))
  · have eq : 192+384*j=960+1152*(j/3) := by omega
    rw [eq]
    apply TailEvenCleanMore.transfer960_1152
    intro i odd b
    exact pay i odd (Nat.le_trans b (by unfold cap;omega))

theorem transfer128 (t : Nat) : BoundedClean cap (128*t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro pay
    by_cases zero : t=0
    · subst t
      simpa using Base0Rank1_128.transfer0
    have pb : Transfer (96*t) := by
      have paySmall : ∀ i, Clean i → 2*i+1≤cap*(2*(96*t)+1) → Transfer i :=
        fun i odd b => pay i odd (Nat.le_trans b (Nat.mul_le_mul_left cap (by omega)))
      by_cases four : t%4=0
      · let q := 3*(t/4)
        have smaller : q<t := by dsimp [q]; omega
        have eq : 96*t=128*q := by dsimp [q]; omega
        rw [eq]
        apply ih q smaller
        rw [←eq]
        exact paySmall
      · by_cases odd : t%2=1
        · have eq : 96*t=96+192*(t/2) := by omega
          rw [eq]
          apply baseOdd (t/2)
          rw [←eq]
          exact paySmall
        · have eq : 96*t=192+384*(t/4) := by omega
          rw [eq]
          apply base192 (t/4)
          rw [←eq]
          exact paySmall
    intro hx
    have hb : Converges (X (96*t)) := by
      have reached := (converges_shift (X (128*t)) 2).mpr hx
      rw [(Base0Rank1_128.highX t).1] at reached
      exact reached
    exact transport (Base0Rank1_128.highYb t) (Base0Rank1_128.highYa t) (pb hb)
theorem transferDiv96 (i : Nat) (multiple : 96 ∣ i) : BoundedClean cap i := by
  obtain ⟨t,rfl⟩ := multiple
  by_cases four : t%4=0
  · rw [show 96*t=128*(3*(t/4)) by omega]
    exact transfer128 _
  · by_cases odd : t%2=1
    · rw [show 96*t=96+192*(t/2) by omega]
      exact baseOdd _
    · rw [show 96*t=192+384*(t/4) by omega]
      exact base192 _
#print axioms firstAux
#print axioms transfer96_192
#print axioms transfer576_1152
#print axioms baseOdd
#print axioms base192
#print axioms transfer128
#print axioms transferDiv96
end TailEvenCleanRecurrence
