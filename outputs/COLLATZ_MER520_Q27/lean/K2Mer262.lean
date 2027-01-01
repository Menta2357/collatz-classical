import Golden149Comp2957
import Mer263Interface
import Power263
import MER262
import Mer265NewDown

namespace K2Mer262
open CentralBridge (LiveNow Rest)
open CollatzCharacterBridge.CoberturaInverted (Transfer Converges)
open Power263 (A J)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 512

abbrev Prior := GGComp2957.Updated
abbrev Added := Mer263.Added A
abbrev Updated := Mer263.Updated Prior A
abbrev Remaining := Mer263.Remaining Prior A
def Fresh := ∀ t, LiveNow (A t) ∧ ¬Prior (A t)
def Retained := ∀ t, LiveNow (J t) ∧ ¬Prior (J t)

theorem align (k : Nat) :
    Pivot259.i (Power263.ap k) = MER262.i k ∧
    Pivot259.j (Power263.ap k) = MER262.j k := by
  have ⟨hj,hi⟩ := Pivot259.index (Power263.ap k)
  change 9*Pivot259.j (Power263.ap k)+7=2^286*MER262.w k at hj
  change 2^164*(27*Pivot259.i (Power263.ap k)+20)+1=3^287*MER262.w k at hi
  constructor
  · unfold MER262.i
    rw [←hi, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_comm 20 (2^164),
        Nat.add_sub_cancel, ←Nat.mul_assoc, Nat.mul_comm (2^164) 27,
        Nat.mul_div_cancel_left _ (by decide : 0 < 27*2^164)]
  · unfold MER262.j
    rw [←hj, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 9)]

theorem transport
    (admission : ∀ k, (LiveNow (MER262.i k) ∧ ¬Prior (MER262.i k)) ∧
      (LiveNow (MER262.j k) ∧ ¬Prior (MER262.j k))) : Fresh ∧ Retained := by
  have both (k : Nat) :
      (LiveNow (Pivot259.i (Power263.ap k)) ∧ ¬Prior (Pivot259.i (Power263.ap k))) ∧
      (LiveNow (Pivot259.j (Power263.ap k)) ∧ ¬Prior (Pivot259.j (Power263.ap k))) := by
    rw [(align k).1, (align k).2]
    exact admission k
  exact ⟨fun t => (both (Power263.r t)).1, fun t => (both (Power263.r t)).2⟩

theorem preserve_all_cuts (x : Nat) : Prior x → Updated x := Or.inl
theorem sourceRetained (hr : Retained) (t : Nat) : LiveNow (J t) ∧ ¬Updated (J t) := by
  refine ⟨(hr t).1, ?_⟩
  rintro (p|⟨s,e⟩)
  · exact (hr t).2 p
  · exact Power263.separate t s e

theorem pay (hr : Retained) (rem : Remaining) (t : Nat) : Transfer (A t) :=
  Mer263.pay Prior A J Power263.route hr Power263.separate rem t

theorem restore (hr : Retained) : Remaining → GGComp2957.Remaining :=
  Mer263.restore Prior A J Power263.route hr Power263.separate

theorem remaining_iff (hr : Retained) : GGComp2957.Remaining ↔ Remaining :=
  Mer263.remaining_iff Prior A J Power263.route hr Power263.separate

theorem convergence_iff_remaining (hr : Retained) :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  GGComp2957.convergence_iff_remaining.trans (remaining_iff hr)

theorem exact_delta (hf : Fresh) (x : Nat) :
    (LiveNow x ∧ ¬Prior x ∧ Updated x) ↔ Added x :=
  Mer263.exact_delta Prior A hf x

theorem certificate (hf : Fresh) (hr : Retained) :
    (GGComp2957.Remaining ↔ Remaining) ∧
    (∀ x, (LiveNow x ∧ ¬Prior x ∧ Updated x) ↔ Added x) :=
  Mer263.certificate Prior A J Power263.route hr Power263.separate hf

theorem gain (hf : Fresh) (t : Nat) : LiveNow (A t) ∧ ¬Prior (A t) ∧ Updated (A t) :=
  (exact_delta hf _).mpr ⟨t,rfl⟩
theorem admitted : Fresh ∧ Retained := transport MER262.simultaneous
theorem down (t : Nat) : P53Balance.NewDown (A t) (J t) := Mer265.down (Power263.n t)
theorem sealedCertificate :
    (GGComp2957.Remaining ↔ Remaining) ∧
    (∀ x, (LiveNow x ∧ ¬Prior x ∧ Updated x) ↔ Added x) :=
  certificate admitted.1 admitted.2
theorem remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  convergence_iff_remaining admitted.2
theorem retained_all (t : Nat) : LiveNow (J t) ∧ ¬Updated (J t) :=
  sourceRetained admitted.2 t
theorem everyFresh (t : Nat) : LiveNow (A t) ∧ ¬Prior (A t) ∧ Updated (A t) :=
  gain admitted.1 t
theorem net (x : Nat) :
    (LiveNow x ∧ ¬Prior x ∧ Updated x) ↔ ∃ t, x = A t := sealedCertificate.2 x
theorem recover : Remaining → GGComp2957.Remaining := restore admitted.2
theorem distinct : Function.Injective A := Power263.aStrict.injective
end K2Mer262
