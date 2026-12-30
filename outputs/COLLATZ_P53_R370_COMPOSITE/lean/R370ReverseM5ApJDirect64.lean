import R370Y58ReverseM5

namespace R370ReverseM5ApJDirect64
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open R370Y58ReverseM5 (apJ J0)
open R370ReserveXVetoAP62 (modulus)
open TerrasClock (orbit)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def cylinder : Prog := ⟨12912848999676903301,2^64⟩
def terminal : Prog := ⟨315201862210576907,3^37⟩

theorem xHit (h : Nat) : orbit (X (cylinder.at h)) 64=terminal.at h := by
  simpa only [xp_at] using
    meet_sound (xp cylinder) 64 terminal 0 (by decide +kernel) h

theorem yHit (h : Nat) : orbit (Y (cylinder.at h)) 64=terminal.at h := by
  simpa only [yp_at] using
    meet_sound (yp cylinder) 64 terminal 0 (by decide +kernel) h

theorem cylinderTransfer (h : Nat) : Transfer (cylinder.at h) := by
  intro hx
  have E := (converges_shift (X (cylinder.at h)) 64).mpr hx
  rw [xHit, ←yHit h] at E
  exact (converges_shift (Y (cylinder.at h)) 64).mp E

theorem apJForm (n : Nat) :
    apJ n=J0+modulus*(3505953353861431296*n) := by
  unfold apJ R370Y58ReverseM5.r R370Y58Height.j Prog.at J0
  simp only [Nat.mul_add]
  rw [show 876488338465357824*(4*6274)=21996351342126619951104 by decide, ←Nat.add_assoc,
    show 134207651250809339781+21996351342126619951104=22130558993377429290885 by decide]
  congr 1
  calc
    876488338465357824*(4*(modulus*n)) = modulus*((4*876488338465357824)*n) := by ac_rfl
    _ = _ := by rw [show (4:Nat)*876488338465357824=3505953353861431296 by decide]

theorem apJCylinder (n : Nat) :
    apJ n=cylinder.at (1199+2^132*3^147*n) := by
  rw [apJForm]
  change 22130558993377429290885+modulus*(3505953353861431296*n)=
    12912848999676903301+2^64*(1199+(2^132*3^147)*n)
  rw [Nat.mul_add,←Nat.add_assoc]
  have C : modulus*3505953353861431296=2^64*(2^132*3^147) := by decide +kernel
  rw [←Nat.mul_assoc modulus,←Nat.mul_assoc (2^64),C]

theorem apJTransfer (n : Nat) : Transfer (apJ n) := by
  rw [apJCylinder]
  exact cylinderTransfer _

abbrev Prior := R370Y58ReverseM5Rebased.Updated
def Cut (i : Nat) : Prop := ∃ n, i=apJ n
def Updated (i : Nat) : Prop := Prior i ∨ Cut i
def Remaining : Prop := Rest Updated

theorem remaining_iff : R370Y58ReverseM5Rebased.Remaining ↔ Remaining := by
  constructor
  · exact fun rem i live outside => rem i live (fun old => outside (.inl old))
  · intro rem i live outside
    by_cases hit : Cut i
    · obtain ⟨n,rfl⟩ := hit
      exact apJTransfer n
    · exact rem i live (fun H => H.elim outside hit)

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370Y58ReverseM5Rebased.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Cut i := by
  constructor
  · rintro ⟨_,outside,old|hit⟩
    · exact (outside old).elim
    · exact hit
  · rintro ⟨n,rfl⟩
    have H := R370Y58ReverseM5Rebased.sourceRetained n
    exact ⟨H.1,H.2,.inr ⟨n,rfl⟩⟩

theorem preserve_all_cuts (i : Nat) (old : Prior i) : Updated i := .inl old

theorem everyFresh (n : Nat) : LiveNow (apJ n) ∧ ¬Prior (apJ n) ∧ Updated (apJ n) :=
  (exact_delta _).mpr ⟨n,rfl⟩

theorem witness : LiveNow 22130558993377429290885 ∧ ¬Prior 22130558993377429290885 ∧ Updated 22130558993377429290885 :=
  everyFresh 0

end R370ReverseM5ApJDirect64
