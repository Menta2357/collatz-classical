import MersenneFreeRank
import R370MersenneSecondAnchor

namespace MersenneFreeBridge
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open MersenneFirstGate (Paid)
open MersenneFreeRank
open R370GlobalLeastHard (Hard Joined)

theorem lower {i : Nat} (small : ∀ j<i, ¬Hard j) :
    ∀ j<i, ∃ a b, orbit (X j) a=orbit (Y j) b :=
  fun j lt => Classical.byContradiction (small j lt)

theorem region {i : Nat} (small : ∀ j<i, ¬Hard j) :
    ∀ p, Paid i p → Converges p :=
  fun p price => R370RegionNineSixteenths.regionNineSixteenths i small p price.1 price.2

theorem finite {i : Nat} (small : ∀ j<i, ¬Hard j) :
    ∃ T : Nat, ∀ n, Future (Ready i) n ↔
      ∃ p < Y i, Ready i p ∧ ∃ k ≤ T, orbit p k=n :=
  finite_future (lower small) (region small)

theorem transfer_hit {i m c V d : Nat} (hm : 4 ≤ m) (entry : 9*i+7=2^m)
    (origin : orbit (Y i) (m+c)=V) (hit : Future (Ready i) (orbit V d))
    (small : ∀ j<i, ¬Hard j) : ¬Hard i := by
  have reached := terminal hit (lower small) (region small)
  rw [←origin,←TerrasClock.orbit_add] at reached
  obtain ⟨k,eq⟩ := (converges_shift (Y i) (m+c+d)).mp reached
  obtain ⟨t,xt⟩ := R370MersenneSecondAnchor.xConverges i m (by omega) entry
  exact fun hard => hard ⟨t,k,xt.trans eq.symm⟩

end MersenneFreeBridge
