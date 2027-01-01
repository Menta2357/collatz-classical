import Base0RouteResidual

namespace Base0WholeGuard
open CollatzCharacterBridge.CoberturaInverted Base0Regional574 Base0Variable620 Base0Immediate46 VecinosResiduals

def v (j : Nat) := 72832020+229582512*j

theorem labels (j : Nat) : X (v j)=Base0RouteResidual.pivot j ∧
    Y (v j)=9*Base0RouteResidual.pivot j+2 ∧
    w (aux j)-v j=2992841704+9434093904*j ∧ v j<w (aux j) := by
  unfold X Y v Base0RouteResidual.pivot w aux; omega

theorem neighbor (j : Nat) : Fusion701Pruned.NeighborGuard (v j) ↔ j%4=3 := by
  have small : (81936023+258280326*j)%8=1 ↔ j%4=3 := by
    have e : 81936023+258280326*j=(7+6*(j%4))+8*(10242002+32285040*j+3*(j/4)) := by omega
    rw [e,Nat.add_mul_mod_self_left]
    omega
  unfold Fusion701Pruned.NeighborGuard v
  constructor
  · rintro (⟨a,k,c,e,res,phase⟩ | ⟨a,k,c,e,res,phase⟩)
    · cases k with
      | zero =>
        simp only [Nat.pow_zero,Nat.mul_one,Nat.one_mul] at res phase
        have ec : c=81936023+258280326*j := by omega
        exact small.mp (ec ▸ phase)
      | succ k =>
        have f : 2*4^(k+1)*c=8*(4^k*c) := by
          rw [Nat.pow_succ]; change 2*(4^k*4)*c=(2*4)*(4^k*c); ac_rfl
        rw [f] at res; omega
    · omega
  · intro h
    left
    exact ⟨18208005+57395628*j,0,81936023+258280326*j,by omega,by omega,by simpa using small.mpr h⟩

theorem vBase (j : Nat) (g : j%4≠3) : LowRank (v j) ∧ Eligible0 (v j) := by
  refine ⟨⟨1,36416011+114791256*j,by decide,by omega,by unfold v; omega⟩,?_,?_,?_⟩
  · rintro ⟨m,e⟩; unfold v at e; omega
  · rintro ⟨m,e⟩; unfold v at e; omega
  · exact fun n => g ((neighbor j).mp n)

theorem descend (j : Nat) (pv : Transfer (v j)) : Transfer (w (aux j)) := by
  obtain ⟨entry,odd⟩ := exactOrder j
  obtain ⟨l,r⟩ := Base0Early620.cut (aux j) 11 (d j) (by decide) entry odd
  rw [(Base0RouteResidual.pivotValue j).1,← (labels j).1] at l
  rw [(Base0RouteResidual.pivotValue j).1,← (labels j).2.1] at r
  intro hx
  have c := (converges_shift _ 26).mpr hx
  change TerrasClock.orbit (X (w (aux j))) 26=X (v j) at l
  rw [l] at c
  have cy := pv c
  rw [← r] at cy
  have ya := auxiliary j ((converges_shift _ 13).mp cy)
  apply (converges_shift _ 13).mp
  rw [(py _).1]; exact ya

def Remaining0 := ∀ i, LowRank i → Eligible0 i → (¬ ∃ j, i=w (aux j)) → Transfer i

theorem restore (rem : Remaining0) : LowResidual0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro rank elig
    by_cases covered : ∃ j, i=w (aux j)
    · obtain ⟨j,rfl⟩ := covered
      by_cases phase : j%4=3
      · rw [show aux j=t (j/4) by unfold aux t; omega]
        exact physical _
      · obtain ⟨rankV,eligV⟩ := vBase j phase
        exact descend j (ih _ (labels j).2.2.2 rankV eligV)
    · exact rem i rank elig covered

theorem remaining_iff : LowResidual0 ↔ Remaining0 :=
  ⟨fun b i r e _ => b i r e,restore⟩

theorem equivalence : (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ Base65FiveResidual.Remaining65) := by
  rw [Base0RouteResidual.equivalence,← Base0RouteResidual.restore,remaining_iff]

theorem eligible (s : Nat) : LowRank (w (aux s)) ∧ Eligible0 (w (aux s)) := by
  have indexValue : w (aux s)=3065673724+9663676416*s := by unfold w aux; omega
  rw [indexValue]
  constructor
  · exact ⟨1,1532836863+4831838208*s,by decide,by omega,by omega⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨m, hm⟩
      omega
    · rintro ⟨m, hm⟩
      omega
    · rintro (⟨b, k, c, atIndex, reserve, phase⟩ | ⟨b, _, _, atIndex, _, _⟩)
      · have residue : (9 * b + 1) % 64 = 56 := by omega
        cases k with
        | zero =>
          simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at reserve phase
          omega
        | succ k =>
          have factor : 2 * 4 ^ (k + 1) * c = 8 * (4 ^ k * c) := by
            rw [Nat.pow_succ]
            change 2 * (4 ^ k * 4) * c = (2 * 4) * (4 ^ k * c)
            ac_rfl
          rw [factor] at reserve
          cases k with
          | zero =>
            simp at reserve phase
            omega
          | succ k =>
            have factor : 8 * (4 ^ (k + 1) * c) = 32 * (4 ^ k * c) := by
              rw [Nat.pow_succ]
              change 8 * ((4 ^ k * 4) * c) = (8 * 4) * (4 ^ k * c)
              ac_rfl
            rw [factor] at reserve
            omega
      · omega


end Base0WholeGuard
