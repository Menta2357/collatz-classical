import TailTerminalPlusTwo
namespace KraftLateCut
open Phase85Unweighted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def evenAnchor : Prog := ⟨4079,8192⟩
def oddAnchor : Prog := ⟨8175,8192⟩

theorem evenPhysical (v : Nat) :
    orbit (evenAnchor.at v) 11=4357+8748*v ∧
    orbit (evenAnchor.at v) 13=3268+6561*v := by
  constructor
  · exact meet_sound evenAnchor 11 ⟨4357,8748⟩ 0 (by decide +kernel) v
  · exact meet_sound evenAnchor 13 ⟨3268,6561⟩ 0 (by decide +kernel) v

theorem evenDescends (v : Nat) : orbit (evenAnchor.at v) 13<evenAnchor.at v := by
  rw [(evenPhysical v).2]
  dsimp [evenAnchor,Prog.at]; omega

theorem oddPhysical (v : Nat) :
    orbit (oddAnchor.at v) 11=8731+8748*v ∧
    orbit (oddAnchor.at v) 12=13097+13122*v := by
  constructor
  · exact meet_sound oddAnchor 11 ⟨8731,8748⟩ 0 (by decide +kernel) v
  · exact meet_sound oddAnchor 12 ⟨13097,13122⟩ 0 (by decide +kernel) v

theorem oddNoPay (v e m : Nat) (he : 0<e)
    (eq : 3*m+1=2^e*orbit (oddAnchor.at v) 12) :
    oddAnchor.at v < m := by
  rw [(oddPhysical v).2] at eq
  have E : 2≤2^e := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤e by omega)
  have L := Nat.mul_le_mul_right (13097+13122*v) E
  dsimp [oddAnchor,Prog.at]; omega

theorem parityGuard (A H t : Nat) (ha : A%2=1) (hh : H%2=1) :
    (4096*A-17+4096*H*t)%8192=if t%2=0 then 4079 else 8175 := by
  have hp : (H*t)%2=t%2 := by rw [Nat.mul_mod,hh];simp
  have h : 0<A := by omega
  by_cases ht : t%2=0
  · rw [if_pos ht]
    have p : H*t=2*((H*t)/2) := by omega
    have a : A=2*(A/2)+1 := by omega
    rw [show 4096*H*t=4096*(H*t) by ac_rfl,p,a]
    omega
  · rw [if_neg ht]
    have p : H*t=2*((H*t)/2)+1 := by omega
    have a : A=2*(A/2)+1 := by omega
    rw [show 4096*H*t=4096*(H*t) by ac_rfl,p,a]
    omega

theorem universalClass (n : Nat) (h : n%8192=4079) : orbit n 13<n := by
  have eq : n=evenAnchor.at (n/8192) := by dsimp [evenAnchor,Prog.at]; omega
  rw [eq]
  exact evenDescends _

#print axioms evenDescends
#print axioms oddNoPay
#print axioms parityGuard
#print axioms universalClass
end KraftLateCut
