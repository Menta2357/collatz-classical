import FreshLastThreeOne
import K16Rest28Q19ThreeRepairUnion
namespace NexoLastThreeRepairFresh
open Q19Second (org)
open CentralBridge
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem witness3 : LiveNow (org 109983166082) ∧ ¬K16Rest28Q19ThreeRepairUnion.Candidate (org 109983166082) := by
  obtain ⟨hl,old⟩ := NexoLastThreeFresh.witness3
  refine ⟨hl,?_⟩
  rintro (prev|⟨v,hv,eqv⟩)
  · exact old prev
  · have he : v=109983166082 := by
      unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
      omega
    subst v
    rcases hv with (⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩)|(⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩)
    · unfold NexoQ19ThreeRepairH3.idx at hq; omega
    · unfold NexoQ19ThreeRepairH4.idx at hq; omega
    · unfold NexoQ19ThreeRepairH5.idx at hq; omega
    · unfold NexoQ19ThreeFullH3.idx at hq; omega
    · unfold NexoQ19ThreeFullH4.idx at hq; omega
    · unfold NexoQ19ThreeFullH5.idx at hq; omega
#print axioms witness3

theorem witness5 : LiveNow (org 250050081578) ∧ ¬K16Rest28Q19ThreeRepairUnion.Candidate (org 250050081578) := by
  obtain ⟨hl,old⟩ := NexoLastThreeFresh.witness5
  refine ⟨hl,?_⟩
  rintro (prev|⟨v,hv,eqv⟩)
  · exact old prev
  · have he : v=250050081578 := by
      unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
      omega
    subst v
    rcases hv with (⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩)|(⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩)
    · unfold NexoQ19ThreeRepairH3.idx at hq; omega
    · unfold NexoQ19ThreeRepairH4.idx at hq; omega
    · unfold NexoQ19ThreeRepairH5.idx at hq; omega
    · unfold NexoQ19ThreeFullH3.idx at hq; omega
    · unfold NexoQ19ThreeFullH4.idx at hq; omega
    · unfold NexoQ19ThreeFullH5.idx at hq; omega
#print axioms witness5

theorem witness4 : LiveNow (org 33524402106) ∧ ¬K16Rest28Q19ThreeRepairUnion.Candidate (org 33524402106) := by
  obtain ⟨hl,old⟩ := NexoLastThreeFresh.witness4
  refine ⟨hl,?_⟩
  rintro (prev|⟨v,hv,eqv⟩)
  · exact old prev
  · have he : v=33524402106 := by
      unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
      omega
    subst v
    rcases hv with (⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩)|(⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩)
    · unfold NexoQ19ThreeRepairH3.idx at hq; omega
    · unfold NexoQ19ThreeRepairH4.idx at hq; omega
    · unfold NexoQ19ThreeRepairH5.idx at hq; omega
    · unfold NexoQ19ThreeFullH3.idx at hq; omega
    · unfold NexoQ19ThreeFullH4.idx at hq; omega
    · unfold NexoQ19ThreeFullH5.idx at hq; omega
#print axioms witness4
end NexoLastThreeRepairFresh

