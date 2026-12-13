import Base0Q12H5H4R0

namespace CollatzResidualBase0Rank0Q12H5H4R0

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals TerrasClock
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Corte58Q12 (aQ V PriorFresh Removed58 RemovedQ12)
open Base0Q12H5H4R0 (Delta Removed)

def Remaining0 : Prop := Base0Q12H5H4R0.Remaining0

theorem remaining_iff : CollatzResidualBase0Rank0Corte58Q12.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
      noDirect17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve no58 noQ12 _ =>
    old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
      noDirect17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve no58 noQ12,
    Base0Q12H5H4R0.restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0Corte58Q12.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔
      (∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
        ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
        ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
        ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i →
        ¬Base0K1L15Odds.Removed i → ¬Base0K1L15Even24.Removed i →
        ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed i →
        ¬Base0K1L15Even12.Removed i →
        ¬CollatzResidualBase0Rank0K1L15Exit147.Removed i →
        ¬Base0K1Q9.Removed i → ¬Base0Reserve15.Removed i →
        ¬Base0Corte58Q12.Removed58 i → ¬Base0Corte58Q12.RemovedQ12 i →
        ¬Removed i → Transfer i) :=
  convergence_iff_remaining

theorem delta_iff (z : Nat) :
    Delta z ↔ ((z%32=30 ∧ z%4096≠862) ∨ z%64=14) :=
  Iff.rfl

theorem removed_iff (z : Nat) : Removed (aQ z) ↔ Delta z := by
  constructor
  · rintro ⟨w,eq,hit⟩
    have same : z=w := by unfold aQ at eq; omega
    simpa only [same] using hit
  · exact fun hit => ⟨z,rfl,hit⟩

private theorem reserve12_phase (z : Nat) : 4096 ∣ V z ↔ z%4096=862 := by
  rw [Base0Corte58Q12.reserve12_iff]
  constructor
  · rintro ⟨n,h⟩
    omega
  · intro h
    exact ⟨z/4096,by omega⟩

theorem fresh (z : Nat) (hit : Delta z) :
    PriorFresh (aQ z) ∧ ¬Removed58 (aQ z) ∧ ¬RemovedQ12 (aQ z) ∧ Removed (aQ z) := by
  refine ⟨Base0Corte58Q12.priorFreshQ z,CollatzResidualBase0Rank0Corte58Q12.noRemoved58 z,
    ?_,(removed_iff z).mpr hit⟩
  intro old
  have high := (CollatzResidualBase0Rank0Corte58Q12.removedQ12_iff z).mp old
  have phase := (reserve12_phase z).mp high
  rcases (delta_iff z).mp hit with ⟨_,different⟩ | fourteen
  · exact different phase
  · omega

theorem pending44721 :
    PriorFresh 44721 ∧ ¬Removed58 44721 ∧ ¬RemovedQ12 44721 ∧ ¬Removed 44721 := by
  obtain ⟨prior,no58,noQ12⟩ := CollatzResidualBase0Rank0Corte58Q12.pending44721
  refine ⟨prior,no58,noQ12,?_⟩
  change ¬Removed (aQ 0)
  rw [removed_iff, delta_iff]
  decide

private theorem V_book (z : Nat) :
    V z = 6+19*z+64*(22106+46161136039856776541*z) := by
  unfold V
  omega

private theorem guard16 (z : Nat) : 16 ∣ V z ↔ z%16=14 := by
  rw [V_book]
  generalize 22106+46161136039856776541*z = k
  constructor
  · rintro ⟨n,e⟩
    have multiplied : 162+z+512*z+1728*k=16*(27*n) := by omega
    omega
  · intro phase
    exact ⟨17+19*(z/16)+4*k,by omega⟩

theorem guard32 (z : Nat) : 32 ∣ V z ↔ z%32=30 := by
  rw [V_book]
  generalize 22106+46161136039856776541*z = k
  constructor
  · rintro ⟨n,e⟩
    have multiplied : 162+z+512*z+1728*k=32*(27*n) := by omega
    omega
  · intro phase
    exact ⟨18+19*(z/32)+2*k,by omega⟩

private theorem y65Parity (j : Nat) :
    (orbit (Y (aQ (14+32*j))) 65)%2=j%2 := by
  calc
    (orbit (Y (aQ (14+32*j))) 65)%2 =
        (3877535427347969362106+8862938119652501095929*j)%2 :=
      congrArg (fun x : Nat => x%2) (Base0Q12H5H4R0.y65 j).1
    _ = j%2 := by omega

theorem guardH4R0 (z : Nat) :
    (16 ∣ V z ∧ ¬32 ∣ V z ∧ (orbit (Y (aQ z)) 65)%2=0) ↔ z%64=14 := by
  rw [guard16, guard32]
  constructor
  · rintro ⟨low,notHigh,even⟩
    obtain ⟨j,rfl⟩ : ∃ j, z=14+32*j := ⟨z/32,by omega⟩
    have parity := y65Parity j
    omega
  · intro phase
    obtain ⟨j,rfl⟩ : ∃ j, z=14+32*j := ⟨z/32,by omega⟩
    have parity := y65Parity j
    exact ⟨by omega,by omega,by omega⟩

theorem complement (z : Nat) (noQ12 : ¬4096 ∣ V z) :
    ¬Delta z ↔ z%64≠14 ∧ z%32≠30 := by
  have different : z%4096≠862 := fun eq => noQ12 ((reserve12_phase z).mpr eq)
  rw [delta_iff]
  omega

theorem transferDelta (rem : Remaining0) (z : Nat) (hit : Delta z) : Transfer (aQ z) := by
  apply Base0Q12H5H4R0.selector rem z
  rcases (delta_iff z).mp hit with ⟨phase,_⟩ | phase
  · exact Or.inl phase
  · exact Or.inr phase

end CollatzResidualBase0Rank0Q12H5H4R0
