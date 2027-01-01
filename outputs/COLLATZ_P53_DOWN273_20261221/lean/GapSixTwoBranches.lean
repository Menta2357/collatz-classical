import GapSixMacro
namespace GapSixTwoBranches
open Phase85Unweighted
open TerrasClock (orbit orbit_add)

theorem block29 (q : Nat) :
    orbit (23+32*q) 5=20+27*q ∧ orbit (29+32*q) 5=26+27*q :=
  ⟨meet_sound ⟨23,32⟩ 5 ⟨20,27⟩ 0 (by decide +kernel) q,
   meet_sound ⟨29,32⟩ 5 ⟨26,27⟩ 0 (by decide +kernel) q⟩

inductive Returns : Nat → Nat → Nat → Prop
  | stop (s : Nat) : Returns s 0 s
  | step28 (q h r : Nat) : Returns (26+27*q) h r → Returns (28+32*q) (h+1) r
  | step29 (q h r : Nat) : Returns (26+27*q) h r → Returns (29+32*q) (h+1) r

theorem physical {s h r : Nat} (run : Returns s h r) :
    orbit (s-6) (5*h)=r-6 ∧ orbit s (5*h)=r := by
  induction run with
  | stop s => exact ⟨rfl,rfl⟩
  | step28 q h r _ ih =>
    have b := GapSixMacro.block q
    rw [show 5*(h+1)=5+5*h by omega,orbit_add,orbit_add,
      show 28+32*q-6=22+32*q by omega,b.1,b.2]
    simpa [show 26+27*q-6=20+27*q by omega] using ih
  | step29 q h r _ ih =>
    have b := block29 q
    rw [show 5*(h+1)=5+5*h by omega,orbit_add,orbit_add,
      show 29+32*q-6=23+32*q by omega,b.1,b.2]
    simpa [show 26+27*q-6=20+27*q by omega] using ih

theorem terminates (s : Nat) : ∃ h r : Nat, Returns s h r ∧ r%32≠28 ∧ r%32≠29 := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    let q := s/32
    by_cases h28 : s%32=28
    · have eq : s=28+32*q := by unfold q; omega
      obtain ⟨h,r,hn,a,b⟩ := ih (26+27*q) (by omega)
      exact ⟨h+1,r,eq.symm ▸ Returns.step28 q h r hn,a,b⟩
    · by_cases h29 : s%32=29
      · have eq : s=29+32*q := by unfold q; omega
        obtain ⟨h,r,hn,a,b⟩ := ih (26+27*q) (by omega)
        exact ⟨h+1,r,eq.symm ▸ Returns.step29 q h r hn,a,b⟩
      · exact ⟨0,s,Returns.stop s,h28,h29⟩

#print axioms physical
#print axioms terminates
end GapSixTwoBranches
