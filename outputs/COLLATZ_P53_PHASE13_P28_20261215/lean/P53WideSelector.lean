import P53WideRoutes0
import P53WideRoutes1
import P53WideRoutes2
import P53WideRoutes3
import P53WideAdmission

namespace P53Wide

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Three (IH U)
open P53Flex (FlexSafe payAffine affineFlex a)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- A new route for each of the five disjoint subcases of l ≡ 15 (mod 32).
    Every invocation of IH keeps the original a fixed. -/
theorem handle15 (s : Nat) (h : s%16=3) (ih : IH (3098965+4194304*s)) :
    Transfer (3098965+4194304*s) := by
  by_cases case3 : s%128=3
  · have eq : 3098965+4194304*s=15681877+536870912*(s/128) := by omega
    rw [eq] at ih ⊢
    exact row3mod128 (s/128) ih
  by_cases case35 : s%128=35
  · have eq : 3098965+4194304*s=149899605+536870912*(s/128) := by omega
    rw [eq] at ih ⊢
    exact row35mod128 (s/128) ih
  by_cases case67 : s%128=67
  · have eq : 3098965+4194304*s=284117333+536870912*(s/128) := by omega
    rw [eq] at ih ⊢
    exact row67mod128 (s/128) ih
  by_cases case99 : s%128=99
  · have eq : 3098965+4194304*s=418335061+536870912*(s/128) := by omega
    rw [eq] at ih ⊢
    exact row99mod128 (s/128) ih
  by_cases case19 : s%32=19
  · have eq : 3098965+4194304*s=82790741+134217728*(s/32) := by omega
    rw [eq] at ih ⊢
    exact row19mod32 (s/32) ih
  · omega

/-- Exhaustive cover of n = 81 + 128s using only U and IH at the original. -/
theorem n81mod128 (s : Nat) (hu : U (a (81+128*s))) (ih : IH (a (81+128*s))) :
    Transfer (a (81+128*s)) := by
  by_cases not0mod8 : s%8=0
  · have eq : 81+128*s=81+1024*(s/8) := by omega
    rw [eq] at hu ih ⊢
    exact P53Flex.n81 (s/8) hu ih
  by_cases not1mod8 : s%8=1
  · have eq : 81+128*s=209+1024*(s/8) := by omega
    rw [eq] at hu ih ⊢
    exact P53Flex.n209 (s/8) hu ih
  have original : a (81+128*s)=3098965+4194304*s := by unfold a; omega
  rw [original] at ih ⊢
  by_cases not3mod16 : s%16=3
  · exact handle15 s not3mod16 ih
  by_cases not987mod1024 : s%1024=987
  · have eq : 3098965+4194304*s=4142877013+4294967296*(s/1024) := by omega
    rw [eq] at ih ⊢
    exact row987mod1024 (s/1024) ih
  by_cases not174mod1024 : s%1024=174
  · have eq : 3098965+4194304*s=732907861+4294967296*(s/1024) := by omega
    rw [eq] at ih ⊢
    exact row174mod1024 (s/1024) ih
  by_cases not23mod64 : s%64=23
  · have eq : 3098965+4194304*s=99567957+268435456*(s/64) := by omega
    rw [eq] at ih ⊢
    exact row23mod64 (s/64) ih
  by_cases not63mod256 : s%256=63
  · have eq : 3098965+4194304*s=267340117+1073741824*(s/256) := by omega
    rw [eq] at ih ⊢
    exact row63mod256 (s/256) ih
  by_cases not997mod1024 : s%1024=997
  · have eq : 3098965+4194304*s=4184820053+4294967296*(s/1024) := by omega
    rw [eq] at ih ⊢
    exact row997mod1024 (s/1024) ih
  by_cases not557mod1024 : s%1024=557
  · have eq : 3098965+4194304*s=2339326293+4294967296*(s/1024) := by omega
    rw [eq] at ih ⊢
    exact row557mod1024 (s/1024) ih
  by_cases not927mod1024 : s%1024=927
  · have eq : 3098965+4194304*s=3891218773+4294967296*(s/1024) := by omega
    rw [eq] at ih ⊢
    exact row927mod1024 (s/1024) ih
  by_cases not1013mod1024 : s%1024=1013
  · have eq : 3098965+4194304*s=4251928917+4294967296*(s/1024) := by omega
    rw [eq] at ih ⊢
    exact row1013mod1024 (s/1024) ih
  by_cases not781mod1024 : s%1024=781
  · have eq : 3098965+4194304*s=3278850389+4294967296*(s/1024) := by omega
    rw [eq] at ih ⊢
    exact row781mod1024 (s/1024) ih
  by_cases not372mod1024 : s%1024=372
  · have eq : 3098965+4194304*s=1563380053+4294967296*(s/1024) := by omega
    rw [eq] at ih ⊢
    exact row372mod1024 (s/1024) ih
  · exact ordinary s ih (ordinarySafe s
      not0mod8 not1mod8 not3mod16 not987mod1024
      not174mod1024 not23mod64 not63mod256 not997mod1024
      not557mod1024 not927mod1024 not1013mod1024 not781mod1024
      not372mod1024)

end P53Wide
