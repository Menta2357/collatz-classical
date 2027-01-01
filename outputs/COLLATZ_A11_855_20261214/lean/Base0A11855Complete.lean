import Base0A11855Rank1C

namespace Base0A11855Complete

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Full 343 modulo 512 transfer. The sole premise is the exterior with this
    entire cylinder removed; all even dependencies are discharged below. -/
theorem transferFamily (rem : Base0A11855.Remaining0) (t : Nat) :
    Transfer (Base0A11855.a t) := by
  have e0 : Transfer (Base0A11855.u0 t) := by
    have h := Base0A11855Rank1.payRow6 rem (773+1152*t)
    have eq : 88+96*(773+1152*t)=Base0A11855.u0 t := by
      unfold Base0A11855.u0; omega
    rw [eq] at h
    exact h
  have e2 : Transfer (Base0A11855.u2 t) := by
    have h := Base0A11855Rank1.payRow3 rem (668670+995328*t)
    have eq : 52+96*(668670+995328*t)=Base0A11855.u2 t := by
      unfold Base0A11855.u2; omega
    rw [eq] at h
    exact h
  have e8 : Transfer (Base0A11855.u8 t) := by
    have h := Base0A11855Rank1.payRow3 rem (870+1296*t)
    have eq : 52+96*(870+1296*t)=Base0A11855.u8 t := by
      unfold Base0A11855.u8; omega
    rw [eq] at h
    exact h
  have e9 : Transfer (Base0A11855.u9 t) := by
    have h := Base0A11855Rank1.payRow4 rem (773+1152*t)
    have eq : 76+96*(773+1152*t)=Base0A11855.u9 t := by
      unfold Base0A11855.u9; omega
    rw [eq] at h
    exact h
  have e10 : Transfer (Base0A11855.u10 t) := by
    have h := Base0A11855Rank1.payRow7 rem (12380+18432*t)
    have eq : 72+96*(12380+18432*t)=Base0A11855.u10 t := by
      unfold Base0A11855.u10; omega
    rw [eq] at h
    exact h
  have e11 : Transfer (Base0A11855.u11 t) := by
    have h := Base0A11855Rank1.payRow38 rem (652+972*t)
    have eq : 1540+1728*(652+972*t)=Base0A11855.u11 t := by
      unfold Base0A11855.u11; omega
    rw [eq] at h
    exact h
  have e12 : Transfer (Base0A11855.u12 t) := by
    have h := Base0A11855Rank1.payRow32 rem (773+1152*t)
    have eq : 228+288*(773+1152*t)=Base0A11855.u12 t := by
      unfold Base0A11855.u12; omega
    rw [eq] at h
    exact h
  exact Base0A11855Leaves.transferFamilyOfEven rem t e0 e2 e8 e9 e10 e11 e12

/-- Restore precisely the integrated parent exterior after paying this cut. -/
theorem restore (rem : Base0A11855.Remaining0) :
    CollatzResidualBase0Rank0A11Cut205.Remaining0 := by
  intro i admitted noFavor no443 noRemoved205
  have no205 : i%256≠205 := by
    intro phase
    exact noRemoved205 ((Base0A11Cut205.support_iff i).mpr phase)
  by_cases phase : i%512=343
  · have eq : i=Base0A11855.a (i/512) := by
      unfold Base0A11855.a; omega
    rw [eq]
    exact transferFamily rem (i/512)
  · exact rem i admitted noFavor no443 no205 phase

end Base0A11855Complete
