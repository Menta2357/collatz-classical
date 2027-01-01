import ShadowOrientedAtlasCount
namespace ShadowOrientedHistorical
open TerrasClock P53Balance CollatzCharacterBridge.CoberturaInverted ShadowOrientedMinimum
set_option maxHeartbeats 1500000

/-- With small root weight, old frozen NewDown implies physical descent
    of the target Y-arm. Thus old paid certificates apply under a forward
    oriented minimum, without changing either range or receipt. -/
theorem payLowWeight {a j : Nat} (h : Minimal a false)
    (w : AutoRank.wt weights522 a≤5) (d : NewDown a j) : Transfer j := by
  have H := Nat.mul_le_mul_right (2*a+1) w
  change newRank a≤5*(2*a+1) at H
  have F := ShadowCharge15Barrier.floor j
  unfold NewDown at d
  have lt : j<a := by omega
  apply payForward h
  change 27*j+20<27*a+20
  omega

theorem get {a : Nat} (h : Minimal a false)
    (w : AutoRank.wt weights522 a≤5) : Rest28Triple.Get a :=
  fun _ _ _ down => payLowWeight h w down

theorem excludesCompression {a : Nat} (w : AutoRank.wt weights522 a≤5)
    (add : CompressionDelta.Added a) : ¬Minimal a false := by
  intro h
  have P := CompressionDelta.paid a add (get h w)
  have B : Converges (X a) ∧ ¬Converges (Y a) := h.1
  exact B.2 (P B.1)

theorem excludesRepair {a : Nat} (w : AutoRank.wt weights522 a≤5)
    (add : RepairDelta.Added a) : ¬Minimal a false := by
  intro h
  have P := RepairDelta.paid a add (get h w)
  have B : Converges (X a) ∧ ¬Converges (Y a) := h.1
  exact B.2 (P B.1)

theorem excludesLastEven {a : Nat} (w : AutoRank.wt weights522 a≤5)
    (add : LastEvenDelta.Added a) : ¬Minimal a false := by
  intro h
  have P := LastEvenDelta.paid a add (get h w)
  have B : Converges (X a) ∧ ¬Converges (Y a) := h.1
  exact B.2 (P B.1)

theorem excludesR7 {a : Nat} (w : AutoRank.wt weights522 a≤5)
    (add : NexoR7Delta.Added a) : ¬Minimal a false := by
  intro h
  have P := NexoR7Delta.paid a add (get h w)
  have B : Converges (X a) ∧ ¬Converges (Y a) := h.1
  exact B.2 (P B.1)

end ShadowOrientedHistorical
