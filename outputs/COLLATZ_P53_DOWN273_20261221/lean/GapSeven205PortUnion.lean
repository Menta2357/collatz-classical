import GapSeven205Book85_21
import GapSeven205Book85_46
import GapSeven205Book85_83
import GapSeven205Book85_186
import GapSeven205Book85_202
import GapSeven205Book85_235
import GapSeven205Book85_237
import GapSeven205Book85_243
import GapSeven205Book85_245
import GapSeven205Book85_249
import GapSeven205Book85_261
import GapSeven205Book85_458
import GapSeven205Book85_462
import GapSeven205Book85_464
import GapSeven205Book85_479
import GapSeven205Book85_481
import GapSeven205Book1107_21
import GapSeven205Book1107_30
import GapSeven205Book1107_32
import GapSeven205Book1107_79
import GapSeven205Book1107_81
import GapSeven205Book1107_82
import GapSeven205Book1107_83
import GapSeven205Book1107_139
import GapSeven205Book1107_226
namespace GapSeven205PortUnion
open CollatzCharacterBridge.CoberturaInverted
open GapSeven205PortEnvelope
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
theorem books : Books := by
  intro n ha em hc
  obtain ⟨r,hr,t,rfl⟩ := hc
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact GapSeven205Book85_21.transfer85_21 t ha em
  · exact GapSeven205Book85_46.transfer85_46 t ha em
  · exact GapSeven205Book85_83.transfer85_83 t ha em
  · exact GapSeven205Book85_186.transfer85_186 t ha em
  · exact GapSeven205Book85_202.transfer85_202 t ha em
  · exact GapSeven205Book85_235.transfer85_235 t ha em
  · exact GapSeven205Book85_237.transfer85_237 t ha em
  · exact GapSeven205Book85_243.transfer85_243 t ha em
  · exact GapSeven205Book85_245.transfer85_245 t ha em
  · exact GapSeven205Book85_249.transfer85_249 t ha em
  · exact GapSeven205Book85_261.transfer85_261 t ha em
  · exact GapSeven205Book85_458.transfer85_458 t ha em
  · exact GapSeven205Book85_462.transfer85_462 t ha em
  · exact GapSeven205Book85_464.transfer85_464 t ha em
  · exact GapSeven205Book85_479.transfer85_479 t ha em
  · exact GapSeven205Book85_481.transfer85_481 t ha em
  · exact GapSeven205Book1107_21.transfer1107_21 t ha em
  · exact GapSeven205Book1107_30.transfer1107_30 t ha em
  · exact GapSeven205Book1107_32.transfer1107_32 t ha em
  · exact GapSeven205Book1107_79.transfer1107_79 t ha em
  · exact GapSeven205Book1107_81.transfer1107_81 t ha em
  · exact GapSeven205Book1107_82.transfer1107_82 t ha em
  · exact GapSeven205Book1107_83.transfer1107_83 t ha em
  · exact GapSeven205Book1107_139.transfer1107_139 t ha em
  · exact GapSeven205Book1107_226.transfer1107_226 t ha em

theorem remaining_iff :
    CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior :=
  GapSeven205PortEnvelope.remaining_iff books

theorem collatz_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔ Exterior :=
  CollatzResidualBase0Rank0P53Phase829.convergence_iff_remaining.trans remaining_iff

#print axioms books
#print axioms remaining_iff
#print axioms collatz_iff_exterior
end GapSeven205PortUnion
