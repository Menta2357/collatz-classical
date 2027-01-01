import ShadowBurdaDyadicBank2RedundantV2
namespace ShadowBurdaDyadicBank1AltReturn
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapReturnV2 (Gap)
open ShadowBurdaDyadicGapDisjoint (Fresh)
open ShadowBurdaDyadicGapRouterBank (Paid)
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
private theorem type (c p : Nat) (H : Paid c p) : c=1 ∨ c=3 ∨ c=9 := by
  cases H <;> decide
private theorem fourFactor (h b : Nat) (hn : h≠0) : (4^h*b)%4=0 := by
  obtain ⟨k,rfl⟩ : ∃ k, h=k+1 := ⟨h-1,by omega⟩
  rw [Nat.pow_succ, show 4^k*4*b=4*(4^k*b) by ac_rfl]
  omega
theorem notPaid0 (v : Nat) (fr : Fresh (6733+524288*v)) (fo : ShadowBurdaDyadicGapAsyncV2.FreshOne (841+65536*v)) :
    ¬Paid 3 (6733+524288*v) := by
  intro H
  generalize E : 6733+524288*v=p at H
  cases H with
  | threeOdd t f fm s F =>
    exact fr f fm s (by rw [←F]; omega)
  | threeReturn h b f fm s F =>
    have H0 : h=0 := by
      by_cases hn : h=0
      · exact hn
      · have D := fourFactor h b hn
        omega
    subst h
    simp at E F
    exact fr f fm s (by omega)
  | threeQuarter h b f fm s F =>
    have H0 : h=0 := by
      by_cases hn : h=0
      · exact hn
      · have D := fourFactor h b hn
        omega
    subst h
    simp at E F
    exact fo f fm s (by omega)
  | threeEvenOdd t h c E' co ph => omega
  | threeEvenEven t h b E' f fm s F => omega
theorem meet17 (v : Nat) :
    orbit (6733+524288*v) 17=orbit (6733+524288*v+3) 17 := by
  have A := meet_sound ⟨6733,524288⟩ 17 ⟨38,2916⟩ 0 (by decide +kernel) v
  have B := meet_sound ⟨6736,524288⟩ 17 ⟨38,2916⟩ 0 (by decide +kernel) v
  rw [show 6733+524288*v+3=6736+524288*v by omega]
  exact A.trans B.symm
theorem notFive (v k c q : Nat) (clk : k%5=0)
    (L : orbit (6733+524288*v) k=q) (R : orbit (6733+524288*v+3) k=q+c)
    (fr : Fresh (6733+524288*v)) (fo : ShadowBurdaDyadicGapAsyncV2.FreshOne (841+65536*v)) :
    ¬Paid c q := by
  intro P
  have C := type c q P
  by_cases Z : k<20
  · have K : k=0 ∨ k=5 ∨ k=10 ∨ k=15 := by omega
    rcases K with K|K|K|K
    · subst k
      change 6733+524288*v=q at L
      change 6733+524288*v+3=q+c at R
      have H : c=3 := by omega
      rw [H,←L] at P
      exact notPaid0 v fr fo P
    · subst k
      have A := meet_sound ⟨6733,524288⟩ 5 ⟨1894,147456⟩ 0 (by decide +kernel) v
      have B := meet_sound ⟨6736,524288⟩ 5 ⟨632,49152⟩ 0 (by decide +kernel) v
      change orbit (6733+524288*v) 5=1894+147456*v at A
      change orbit (6736+524288*v) 5=632+49152*v at B
      rw [show 6733+524288*v+3=6736+524288*v by omega,B] at R
      rw [A] at L
      omega
    · subst k
      have A := meet_sound ⟨6733,524288⟩ 10 ⟨533,41472⟩ 0 (by decide +kernel) v
      have B := meet_sound ⟨6736,524288⟩ 10 ⟨179,13824⟩ 0 (by decide +kernel) v
      change orbit (6733+524288*v) 10=533+41472*v at A
      change orbit (6736+524288*v) 10=179+13824*v at B
      rw [show 6733+524288*v+3=6736+524288*v by omega,B] at R
      rw [A] at L
      omega
    · subst k
      have A := meet_sound ⟨6733,524288⟩ 15 ⟨50,3888⟩ 0 (by decide +kernel) v
      have B := meet_sound ⟨6736,524288⟩ 15 ⟨152,11664⟩ 0 (by decide +kernel) v
      change orbit (6733+524288*v) 15=50+3888*v at A
      change orbit (6736+524288*v) 15=152+11664*v at B
      rw [show 6733+524288*v+3=6736+524288*v by omega,B] at R
      rw [A] at L
      omega

  · have E := meet17 v
    rw [show k=17+(k-17) by omega,orbit_add,E] at L
    rw [show k=17+(k-17) by omega,orbit_add] at R
    omega
end ShadowBurdaDyadicBank1AltReturn
