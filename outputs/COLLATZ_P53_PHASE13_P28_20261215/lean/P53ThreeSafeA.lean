import P53ThreeCore

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open CollatzResidualBase0Rank0A1563P28Q37 (Old Added)
open A1563Clock (Live)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def Safe (i : Nat) : Prop :=
  0<i ∧
  i%2≠0 ∧
  i%3≠2 ∧
  i%2048≠2047 ∧
  i%128≠93 ∧
  i%32≠15 ∧
  i%2048≠1585 ∧
  i%2048≠45 ∧
  i%128≠103 ∧
  i%54≠9 ∧
  i%256≠205 ∧
  i%512≠343 ∧
  i%2048≠443 ∧
  i%2048≠797 ∧
  i%2048≠1387 ∧
  i%2048≠1431 ∧
  i%2048≠1563 ∧
  i%2048≠1917 ∧
  i%2048≠683 ∧
  i%2048≠1365 ∧
  i%1179648≠771

def AffineSafe (b slope : Nat) : Prop :=
  0<b ∧
  b%Nat.gcd slope 2≠0%Nat.gcd slope 2 ∧
  b%Nat.gcd slope 3≠2%Nat.gcd slope 3 ∧
  b%Nat.gcd slope 2048≠2047%Nat.gcd slope 2048 ∧
  b%Nat.gcd slope 128≠93%Nat.gcd slope 128 ∧
  b%Nat.gcd slope 32≠15%Nat.gcd slope 32 ∧
  b%Nat.gcd slope 2048≠1585%Nat.gcd slope 2048 ∧
  b%Nat.gcd slope 2048≠45%Nat.gcd slope 2048 ∧
  b%Nat.gcd slope 128≠103%Nat.gcd slope 128 ∧
  b%Nat.gcd slope 54≠9%Nat.gcd slope 54 ∧
  b%Nat.gcd slope 256≠205%Nat.gcd slope 256 ∧
  b%Nat.gcd slope 512≠343%Nat.gcd slope 512 ∧
  b%Nat.gcd slope 2048≠443%Nat.gcd slope 2048 ∧
  b%Nat.gcd slope 2048≠797%Nat.gcd slope 2048 ∧
  b%Nat.gcd slope 2048≠1387%Nat.gcd slope 2048 ∧
  b%Nat.gcd slope 2048≠1431%Nat.gcd slope 2048 ∧
  b%Nat.gcd slope 2048≠1563%Nat.gcd slope 2048 ∧
  b%Nat.gcd slope 2048≠1917%Nat.gcd slope 2048 ∧
  b%Nat.gcd slope 2048≠683%Nat.gcd slope 2048 ∧
  b%Nat.gcd slope 2048≠1365%Nat.gcd slope 2048 ∧
  b%Nat.gcd slope 1179648≠771%Nat.gcd slope 1179648

theorem affineSafe (b slope t : Nat) (h : AffineSafe b slope) :
    Safe (b+slope*t) := by
  rcases h with ⟨hb,n2,n3,n2047,n93,n15,n1585,n45,n103,n54,n205,n343,n443,n797,n1387,n1431,n1563,n1917,n683,n1365,nD⟩
  unfold Safe
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact affineAvoid n2
  · exact affineAvoid n3
  · exact affineAvoid n2047
  · exact affineAvoid n93
  · exact affineAvoid n15
  · exact affineAvoid n1585
  · exact affineAvoid n45
  · exact affineAvoid n103
  · exact affineAvoid n54
  · exact affineAvoid n205
  · exact affineAvoid n343
  · exact affineAvoid n443
  · exact affineAvoid n797
  · exact affineAvoid n1387
  · exact affineAvoid n1431
  · exact affineAvoid n1563
  · exact affineAvoid n1917
  · exact affineAvoid n683
  · exact affineAvoid n1365
  · exact affineAvoid nD

end P53Three
