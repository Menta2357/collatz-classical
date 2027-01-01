import NexoPhase1021Gap15Direct
namespace NexoPhase1021Gap15EvenHeight
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open NexoPhase1021Gap15Direct (O M pref18 block)
set_option maxHeartbeats 6000000
theorem exitMeet (q : Nat) :
    orbit (2+3*(1779+16384*q)) 14=713+6561*q ∧ orbit (2+27*(1779+16384*q)) 14=713+6561*q := by
  have l := meet_sound ⟨5339,49152⟩ 14 ⟨713,6561⟩ 0 (by decide +kernel) q
  have r := meet_sound ⟨48035,442368⟩ 14 ⟨713,6561⟩ 0 (by decide +kernel) q
  change orbit (5339+49152*q) 14=713+6561*q at l
  change orbit (48035+442368*q) 14=713+6561*q at r
  rw [show 2+3*(1779+16384*q)=5339+49152*q by omega,show 2+27*(1779+16384*q)=48035+442368*q by omega,l,r]
  exact ⟨rfl,rfl⟩
def Support (i : Nat) := ∃ v a z q : Nat, i=O.at v ∧ M v=4^a*z ∧ 3^a*z=1779+16384*q
theorem physical (v a z q : Nat) (e : M v=4^a*z) (g : 3^a*z=1779+16384*q) :
    orbit (X (O.at v)) (32+2*a)=713+6561*q ∧ orbit (Y (O.at v)) (32+2*a)=713+6561*q := by
  constructor
  · rw [show 32+2*a=18+(2*a+14) by omega,orbit_add,(pref18 v).1,e,orbit_add,(block a z).1,g]
    exact (exitMeet q).1
  · rw [show 32+2*a=18+(2*a+14) by omega,orbit_add,(pref18 v).2,e,orbit_add,(block a z).2,g]
    exact (exitMeet q).2
theorem whole (i : Nat) (s : Support i) : Transfer i := by
  obtain ⟨v,a,z,q,rfl,e,g⟩ := s
  intro h
  have L := (converges_shift (X (O.at v)) (32+2*a)).mpr h
  rw [(physical v a z q e g).1] at L
  apply (converges_shift (Y (O.at v)) (32+2*a)).mp
  rw [(physical v a z q e g).2]
  exact L
#print axioms physical
#print axioms whole
end NexoPhase1021Gap15EvenHeight
