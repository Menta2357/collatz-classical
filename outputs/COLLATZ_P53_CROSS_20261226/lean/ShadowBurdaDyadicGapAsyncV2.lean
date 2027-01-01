import ShadowBurdaDyadicGapEvenWitness
namespace ShadowBurdaDyadicGapAsyncV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapReturnV2 (Gap)
open ShadowBurdaDyadicGapDisjoint (Fresh)
open ShadowBurdaDyadicGapRouterBank (Paid)
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
def FreshOne (q : Nat) : Prop := ∀ f : ShadowBurdaGroup1Minus1.PairRow, f∈ShadowBurdaAdjacentEvenV2.rows → ∀ s : Nat, q≠f.root.at s
theorem pair (v : Nat) : Gap 3 (128*v+21) := by
  have A := meet_sound ⟨21,128⟩ 7 ⟨2,9⟩ 0 (by decide +kernel) v
  have B := meet_sound ⟨24,128⟩ 7 ⟨2,9⟩ 0 (by decide +kernel) v
  dsimp only [Prog.at] at A B
  unfold Gap
  rw [show 128*v+21=21+128*v by omega,show 21+128*v+3=24+128*v by omega]
  intro hc
  have C := (converges_shift (24+128*v) 7).mpr hc
  rw [B,←A] at C
  exact (converges_shift (21+128*v) 7).mp C
private theorem type (c p : Nat) (H : Paid c p) : c=1 ∨ c=3 ∨ c=9 := by
  cases H <;> decide
private theorem fourFactor (h b : Nat) (hn : h≠0) : (4^h*b)%4=0 := by
  obtain ⟨k,rfl⟩ : ∃ k, h=k+1 := ⟨h-1,by omega⟩
  rw [Nat.pow_succ, show 4^k*4*b=4*(4^k*b) by ac_rfl]
  omega
theorem notPaid0 (v : Nat) (fr : Fresh (128*v+21)) (fo : FreshOne (16*v+2)) :
    ¬Paid 3 (128*v+21) := by
  intro H
  generalize E : 128*v+21=p at H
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
theorem notFive (v k c q : Nat) (clk : k%5=0)
    (L : orbit (128*v+21) k=q) (R : orbit (128*v+21+3) k=q+c)
    (fr : Fresh (128*v+21)) (fo : FreshOne (16*v+2)) :
    ¬Paid c q := by
  intro P
  have C := type c q P
  by_cases Z : k=0
  · subst k
    change 128*v+21=q at L
    change 128*v+21+3=q+c at R
    have H : c=3 := by omega
    rw [H,←L] at P
    exact notPaid0 v fr fo P
  · by_cases S : k=5
    · subst k
      have A := meet_sound ⟨21,128⟩ 5 ⟨2,12⟩ 0 (by decide +kernel) v
      have B := meet_sound ⟨24,128⟩ 5 ⟨8,36⟩ 0 (by decide +kernel) v
      dsimp only [Prog.at] at A B
      rw [show 128*v+21=21+128*v by omega] at L
      rw [show 128*v+21+3=24+128*v by omega] at R
      change orbit (21+128*v) 5=2+12*v at A
      change orbit (24+128*v) 5=8+36*v at B
      rw [A] at L
      rw [B] at R
      omega
    · have h : 7≤k := by omega
      have A := meet_sound ⟨21,128⟩ 7 ⟨2,9⟩ 0 (by decide +kernel) v
      have B := meet_sound ⟨24,128⟩ 7 ⟨2,9⟩ 0 (by decide +kernel) v
      dsimp only [Prog.at] at A B
      rw [show 128*v+21=21+128*v by omega,show k=7+(k-7) by omega,orbit_add,A] at L
      rw [show 128*v+21+3=24+128*v by omega,show k=7+(k-7) by omega,orbit_add,B] at R
      omega
end ShadowBurdaDyadicGapAsyncV2
