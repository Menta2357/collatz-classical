import R370MidHeightRouterActive
import NexoR71899Latest
namespace R370MidHeightRouterWitness
theorem witness : R370MidHeightRouterActive.Added 49258347 := by
  refine ⟨NexoR71899Latest.freshOdd.1,NexoR71899Latest.freshOdd.2,?_⟩
  exact ⟨NexoTernaryMidHeightRouter.first,NexoTernaryMidHeightRouter.firstGood,0,by decide +kernel⟩
#print axioms witness
end R370MidHeightRouterWitness
