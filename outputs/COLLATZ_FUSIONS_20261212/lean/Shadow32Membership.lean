import CollatzResidualShadow32

namespace Shadow32Membership

open Base0Regional574 VecinosResiduals

private theorem w_low_rank (t : Nat) : LowRank (w t) := by
  refine ⟨1, 31743+36864*t, by decide, by omega, ?_⟩
  unfold w
  simp only [Nat.pow_one]
  omega

private theorem w_eligible0 (t : Nat) : Eligible0 (w t) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    unfold w at hm
    omega
  · rintro ⟨m, hm⟩
    unfold w at hm
    omega
  · rintro (⟨a, k, c, atIndex, reserve, phase⟩ |
      ⟨a, k, c, atIndex, reserve, phase⟩)
    · have h16 : (9*a+1)%16=8 := by unfold w at atIndex; omega
      cases k with
      | zero =>
          have hres : 9*a+1=2*c := by simpa using reserve
          have hphase : c%8=1 := by simpa using phase
          omega
      | succ k =>
          cases k with
          | zero =>
              have h64 : (9*a+1)%64=56 := by unfold w at atIndex; omega
              have hres : 9*a+1=8*c := by omega
              have hphase : (3*c)%8=1 := by simpa using phase
              omega
          | succ k =>
              have power : 4^(k+2)=16*4^k := by
                rw [Nat.pow_add]
                change 4^k*16=16*4^k
                ac_rfl
              rw [show k+1+1=k+2 by omega, power] at reserve
              have h32 : 9*a+1=32*(4^k*c) := by
                calc
                  _ = 2*(16*4^k)*c := reserve
                  _ = (2*16)*(4^k*c) := by ac_rfl
                  _ = 32*(4^k*c) := by rw [show 2*16=32 by decide]
              omega
    · unfold w at atIndex
      have mod4 : w t%4=0 := by unfold w; omega
      omega

/-- Every source in the frozen Shadow32 cylinder really lies in Remaining0's domain. -/
theorem shadow32_admissible (j : Nat) :
    LowRank (w (Base0Shadow32.t j)) ∧ Eligible0 (w (Base0Shadow32.t j)) :=
  ⟨w_low_rank _, w_eligible0 _⟩

end Shadow32Membership
