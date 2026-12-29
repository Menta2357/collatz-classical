import R370ReserveShiftedSeedActive
import NexoReserveShiftedSeedExamples
import K2K13Final
namespace R370ReserveShiftedSeedWitness
theorem guard : R370ReserveShiftedSeedActive.Guard NexoReserveShiftedSeedExamples.row0 := by decide +kernel
theorem witness : R370ReserveShiftedSeedActive.Added 381 := by
  refine ⟨K2K13Final.fresh.1,K2K13Final.fresh.2,?_⟩
  exact ⟨NexoReserveShiftedSeedExamples.row0,guard,0,by decide +kernel⟩
#print axioms guard
#print axioms witness
end R370ReserveShiftedSeedWitness
