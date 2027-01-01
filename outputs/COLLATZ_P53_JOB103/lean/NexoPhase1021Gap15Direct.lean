import Phase85UnweightedChains
namespace NexoPhase1021Gap15Direct
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
set_option maxHeartbeats 6000000
def O : Prog := ⟨29693,262144⟩
def M (v : Nat) := 20066+177147*v
theorem pref18 (v : Nat) :
    orbit (X (O.at v)) 18=2+3*M v ∧ orbit (Y (O.at v)) 18=2+27*M v := by
  have l := meet_sound (xp O) 18 ⟨60200,531441⟩ 0 (by decide +kernel) v
  have r := meet_sound (yp O) 18 ⟨541784,4782969⟩ 0 (by decide +kernel) v
  rw [xp_at] at l
  rw [yp_at] at r
  change orbit (X (O.at v)) 18=60200+531441*v at l
  change orbit (Y (O.at v)) 18=541784+4782969*v at r
  dsimp [M]
  constructor <;> omega
theorem block (a z : Nat) :
    orbit (2+3*(4^a*z)) (2*a)=2+3*(3^a*z) ∧
    orbit (2+27*(4^a*z)) (2*a)=2+27*(3^a*z) := by
  induction a generalizing z with
  | zero => simp [orbit]
  | succ a ih =>
    rw [show 4^(a+1)*z=4*(4^a*z) by rw [Nat.pow_succ]; ac_rfl,
        show 2*(a+1)=2+2*a by omega,orbit_add,orbit_add]
    have l := meet_sound ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) (4^a*z)
    have r := meet_sound ⟨2,108⟩ 2 ⟨2,81⟩ 0 (by decide +kernel) (4^a*z)
    change orbit (2+12*(4^a*z)) 2=2+9*(4^a*z) at l
    change orbit (2+108*(4^a*z)) 2=2+81*(4^a*z) at r
    rw [show 2+3*(4*(4^a*z))=2+12*(4^a*z) by omega,l,
        show 2+27*(4*(4^a*z))=2+108*(4^a*z) by omega,r]
    have i := ih (3*z)
    have E : 4^a*(3*z)=3*(4^a*z) := by ac_rfl
    rw [E] at i
    rw [show 2+9*(4^a*z)=2+3*(3*(4^a*z)) by omega,
        show 2+81*(4^a*z)=2+27*(3*(4^a*z)) by omega,i.1,i.2]
    simp only [Nat.pow_succ]; constructor <;> ac_rfl
theorem exitMeet (q : Nat) :
    orbit (2+3*(474+1024*q)) 10=38+81*q ∧ orbit (2+27*(474+1024*q)) 10=38+81*q := by
  have l := meet_sound ⟨1424,3072⟩ 10 ⟨38,81⟩ 0 (by decide +kernel) q
  have r := meet_sound ⟨12800,27648⟩ 10 ⟨38,81⟩ 0 (by decide +kernel) q
  change orbit (1424+3072*q) 10=38+81*q at l
  change orbit (12800+27648*q) 10=38+81*q at r
  rw [show 2+3*(474+1024*q)=1424+3072*q by omega, show 2+27*(474+1024*q)=12800+27648*q by omega,l,r]
  exact ⟨rfl,rfl⟩
def Support (i : Nat) := ∃ v a z q : Nat, i=O.at v ∧ M v=4^a*z ∧ 3^a*z=474+1024*q
theorem physical (v a z q : Nat) (e : M v=4^a*z) (g : 3^a*z=474+1024*q) :
    orbit (X (O.at v)) (28+2*a)=38+81*q ∧ orbit (Y (O.at v)) (28+2*a)=38+81*q := by
  constructor
  · rw [show 28+2*a=18+(2*a+10) by omega,orbit_add,(pref18 v).1,e,orbit_add,(block a z).1,g]
    exact (exitMeet q).1
  · rw [show 28+2*a=18+(2*a+10) by omega,orbit_add,(pref18 v).2,e,orbit_add,(block a z).2,g]
    exact (exitMeet q).2
theorem whole (i : Nat) (s : Support i) : Transfer i := by
  obtain ⟨v,a,z,q,rfl,e,g⟩ := s
  intro h
  have L := (converges_shift (X (O.at v)) (28+2*a)).mpr h
  rw [(physical v a z q e g).1] at L
  apply (converges_shift (Y (O.at v)) (28+2*a)).mp
  rw [(physical v a z q e g).2]
  exact L
theorem sample : Support 60847101 := by
  refine ⟨232,0, M 232,40154,by decide,by decide,by decide⟩
#print axioms physical
#print axioms whole
#print axioms sample
end NexoPhase1021Gap15Direct
