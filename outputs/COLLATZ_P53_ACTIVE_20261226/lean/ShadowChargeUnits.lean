import ShadowChargeUniformReverse

namespace ShadowChargeUnits
open TerrasClock P53Balance CollatzCharacterBridge.CoberturaInverted
open ShadowChargeChain ShadowChargeUniform ShadowChargeUniformReverse
set_option maxHeartbeats 1500000

def plus : Packet := ⟨0,1,6,by decide +kernel,by decide +kernel⟩
def minus : Packet := ⟨4,12,7,by decide +kernel,by decide +kernel⟩
theorem plusCharge : plus.charge=1 := by decide +kernel
theorem minusCharge : minus.charge= -1 := by decide +kernel

theorem plusTotal (n : Nat) : total (List.replicate n plus)=(n:Int) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,total,plusCharge,ih]; omega

theorem minusTotal (n : Nat) : total (List.replicate n minus)= -(n:Int) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,total,minusCharge,ih]; omega

def units (c : Int) : List Packet :=
  if 0≤c then List.replicate c.toNat plus else List.replicate (-c).toNat minus

theorem unitTotal (c : Int) : total (units c)=c := by
  unfold units
  split
  next h => rw [plusTotal]; omega
  next h => rw [minusTotal]; omega

theorem unitMem {c : Int} {p : Packet} (h : p∈units c) : p=plus ∨ p=minus := by
  unfold units at h
  split at h
  · have := List.eq_of_mem_replicate h
    exact Or.inl this
  · have := List.eq_of_mem_replicate h
    exact Or.inr this

theorem price0 : newRank plus.i=1 := by decide +kernel
theorem price4 : newRank minus.i=9 := by decide +kernel

theorem unitDown {a : Nat} (ha : 25≤a) (c : Int) :
    ∀ p∈units c, NewDown a p.i := by
  intro p hp
  have H := ShadowCharge15Barrier.floor a
  rcases unitMem hp with rfl|rfl
  · unfold NewDown
    rw [price0]
    omega
  · unfold NewDown
    rw [price4]
    omega

/-- All known convergent base packets of index ≥25 admit a forward
    cylinder with strictly cheaper leaves drawn only from types 0 and 4.
    This does NOT establish existence of the base packet at arbitrary index. -/
theorem forward (p : Packet) (large : 25≤p.i) (m : Nat) (hm : 0<m) :
    ∃ d : Nat, 0<d ∧ m∣d ∧ ∀ t,
      (∀ j, NewDown (p.i+d*t) j → Transfer j) → Transfer (p.i+d*t) :=
  uniformTransfer p (units p.charge) (unitTotal _) (unitDown large _) m hm

theorem reverse (p : Packet) (large : 25≤p.i) (m : Nat) (hm : 0<m) :
    ∃ d : Nat, 0<d ∧ m∣d ∧ ∀ t,
      (∀ j, NewDown (p.i+d*t) j → Transfer j) →
      (Converges (Y (p.i+d*t)) → Converges (X (p.i+d*t))) :=
  uniformReverse p (units (-p.charge)) (unitTotal _) (unitDown large _) m hm

/-- Both directions can be imposed on a common positive-step cylinder.
    All auxiliary transfers remain ordinary forward transfers. -/
theorem biCylinder (p : Packet) (large : 25≤p.i) (m : Nat) (hm : 0<m) :
    ∃ d : Nat, 0<d ∧ m∣d ∧ ∀ t,
      (∀ j, NewDown (p.i+d*t) j → Transfer j) →
      (Converges (X (p.i+d*t)) ↔ Converges (Y (p.i+d*t))) := by
  obtain ⟨a,ha,ma,F⟩ := forward p large m hm
  obtain ⟨b,hb,mb,R⟩ := reverse p large m hm
  refine ⟨a*b,Nat.mul_pos ha hb,Nat.dvd_mul_right_of_dvd ma b,?_⟩
  intro t pay
  have f := F (b*t)
  have r := R (a*t)
  have one : a*(b*t)=a*b*t := by ac_rfl
  have two : b*(a*t)=a*b*t := by ac_rfl
  rw [one] at f
  rw [two] at r
  exact ⟨f pay,r pay⟩
end ShadowChargeUnits
