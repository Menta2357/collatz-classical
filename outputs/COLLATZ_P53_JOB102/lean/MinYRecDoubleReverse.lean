import MinYRecDoubleIngress
namespace MinYRecDoubleReverse
open WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore MinYRecDoubleAdmission MinYRecDoubleIngress
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
def jA : Prog := ⟨64213122521900501414677606068043697414827052784117806309103465927669683668995979345117,1328967461743499832627609568713613048151523537242338691144806466449262374071326472142848⟩
def jB : Prog := ⟨263016949849704453794519474454706984611131608203746534642087796439735024308207531400860627,5443450723301375314442688793450959045228640408544619278929127286576178684196153229897105408⟩
def a1 : Prog := ⟨192639367565701504244032818204131092244481158352353418927310397783009051006987938035353,3986902385230499497882828706140839144454570611727016073434419399347787122213979416428544⟩
def b1 : Prog := ⟨1733754308091313538196295363837179830200330425171180770345793580047081459062891442318179,35882121467074495480945458355267552300091135505543144660909774594130084099925814747856896⟩
def a2 : Prog := ⟨789050849549113361383558423364120953833394824611239603926263389319205072924622594202581883,16330352169904125943328066380352877135685921225633857836787381859728536052588459689691316224⟩
def b2 : Prog := ⟨7101457645942020252452025810277088584500553421501156435336370503872845656321603347823236949,146973169529137133489952597423175894221173291030704720531086436737556824473296137207221846016⟩
def z0 : Prog := ⟨2094286494968890473620864886690098455226181272400532655537466173136737932161570570223,43343766788996237946827349707826596342312391195526248863608477440970279358448487366656⟩
def z1 : Prog := ⟨50262875879253371366900757280562362925428350537612783732899188155281710371877693685755,1040250402935909710723856392987838312215497388692629972726603458583286704602763696799744⟩
def z2 : Prog := ⟨9642844319141903452645105897806580323913886108015371563584011229357317990546019450879,199570209880808313031076348426742901815539839046790713941980176384894037695662833795072⟩
theorem L0 : run MinYRecDoubleIngress.y167 139 = some z0 := by decide +kernel
theorem R0 : run a1 146 = some z0 := by decide +kernel
theorem join0 (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (w : Nat) : C (MinYRecDoubleIngress.y167.at w) ↔ C (a1.at w) :=
  (runSound C I w 139 MinYRecDoubleIngress.y167 z0 L0).trans (runSound C I w 146 a1 z0 R0).symm
theorem L1 : run b1 143 = some z1 := by decide +kernel
theorem R1 : run a2 155 = some z1 := by decide +kernel
theorem join1 (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (w : Nat) : C (b1.at w) ↔ C (a2.at w) :=
  (runSound C I w 143 b1 z1 L1).trans (runSound C I w 155 a2 z1 R1).symm
theorem L2 : run b2 29 = some z2 := by decide +kernel
theorem R2 : run MinYRecDoubleIngress.x167 10 = some z2 := by decide +kernel
theorem join2 (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (w : Nat) : C (b2.at w) ↔ C (MinYRecDoubleIngress.x167.at w) :=
  (runSound C I w 29 b2 z2 L2).trans (runSound C I w 10 MinYRecDoubleIngress.x167 z2 R2).symm
theorem reverse167 (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (w : Nat)
    (H1 : C (3*jA.at w+2) → C (27*jA.at w+20))
    (H2 : C (3*jB.at w+2) → C (27*jB.at w+20)) :
    C (h167.at w) → C (s167.at w) := by
  have E1 : a1.at w=3*jA.at w+2 := by simp only [a1,jA,Prog.at,Nat.mul_add,Nat.mul_assoc];omega
  have E2 : b1.at w=27*jA.at w+20 := by simp only [b1,jA,Prog.at,Nat.mul_add,Nat.mul_assoc];omega
  have E3 : a2.at w=3*jB.at w+2 := by simp only [a2,jB,Prog.at,Nat.mul_add,Nat.mul_assoc];omega
  have E4 : b2.at w=27*jB.at w+20 := by simp only [b2,jB,Prog.at,Nat.mul_add,Nat.mul_assoc];omega
  rw [←E1,←E2] at H1
  rw [←E3,←E4] at H2
  exact fun H => (runSound C I w 26 s167 x167 MinYRecDoubleIngress.L167).mpr ((join2 C I w).mp (H2 ((join1 C I w).mp (H1 ((join0 C I w).mp ((runSound C I w 26 h167 y167 MinYRecDoubleIngress.R167).mp H))))))
theorem jASafe : bad.all (chk jA)=true := by decide +kernel
theorem jAWeight (w : Nat) : MinYWeightSupport.wt (jA.at w) MinYWeightSupport.sectors=1 := by
  apply MinYWeightSupport.weightOne
  · simp only [jA,Prog.at]; omega
  · simp only [jA,Prog.at]; omega
  · simp only [jA,Prog.at,MinYWeightSupport.excluded,List.mem_cons,List.mem_nil_iff,or_false]; omega
theorem jARank (w : Nat) : 4096*(MinYWeightSupport.wt (jA.at w) MinYWeightSupport.sectors*(2*(jA.at w)+1)) < 729*(2*(orig167.at w)+1) := by
  rw [jAWeight]
  simp only [Nat.one_mul,jA,orig167,Prog.at]
  omega
theorem jBSafe : bad.all (chk jB)=true := by decide +kernel
theorem jBWeight (w : Nat) : MinYWeightSupport.wt (jB.at w) MinYWeightSupport.sectors=1 := by
  apply MinYWeightSupport.weightOne
  · simp only [jB,Prog.at]; omega
  · simp only [jB,Prog.at]; omega
  · simp only [jB,Prog.at,MinYWeightSupport.excluded,List.mem_cons,List.mem_nil_iff,or_false]; omega
theorem jBRank (w : Nat) : 4096*(MinYWeightSupport.wt (jB.at w) MinYWeightSupport.sectors*(2*(jB.at w)+1)) < 729*(2*(orig167.at w)+1) := by
  rw [jBWeight]
  simp only [Nat.one_mul,jB,orig167,Prog.at]
  omega
end MinYRecDoubleReverse
