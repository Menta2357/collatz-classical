import ShadowBurdaDyadicGapMinus10V2
namespace ShadowBurdaDyadicGapMinus10Tail
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapDisjoint (Fresh)
open ShadowBurdaDyadicGapMeetNet (NoFive)
open ShadowBurdaDyadicGapRouterBank (Paid)
set_option maxHeartbeats 5000000
private theorem type (c p : Nat) (H : Paid c p) : c=1 ∨ c=3 ∨ c=9 := by
  cases H <;> decide
private theorem fourFactor (h b : Nat) (hn : h≠0) : (4^h*b)%4=0 := by
  obtain ⟨k,rfl⟩ : ∃ k, h=k+1 := ⟨h-1,by omega⟩
  rw [Nat.pow_succ, show 4^k*4*b=4*(4^k*b) by ac_rfl]
  omega
theorem notPaid0 (v : Nat) (fr : Fresh (32*v+23)) : ¬Paid 3 (32*v+23) := by
  intro H
  generalize E : 32*v+23=p at H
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
  | threeQuarter h b f fm s F => omega
  | threeEvenOdd t h c E' co ph => omega
  | threeEvenEven t h b E' f fm s F => omega
def TailOK (f : PairRow) (m : Nat) : Prop :=
  ∀ s j, j<f.k → (2*m+j)%5=0 →
    ∀ c q, (c=1 ∨ c=3 ∨ c=9) →
    orbit (3*f.root.at s+2) j=q → orbit (f.root.at s+2) j=q+c → False
theorem tailMeet (f : PairRow) (fm : f∈ShadowBurdaDyadicOddPort.rows) (s : Nat) :
    orbit (3*f.root.at s+2) f.k=orbit (f.root.at s+2) f.k := by
  have H := ShadowBurdaDyadicOddPort.pairValid f fm
  simp only [valid,Bool.and_eq_true] at H
  have L := meet_sound (small ShadowBurdaDyadicOddPort.bank.shape f.root) f.k f.terminal 0 H.1 s
  have R := meet_sound (large ShadowBurdaDyadicOddPort.bank.shape f.root) f.k f.terminal 0 H.2 s
  rw [smallAt] at L
  rw [largeAt] at R
  change orbit (f.root.at s+2) f.k=f.terminal.at s at L
  change orbit (3*f.root.at s+2) f.k=f.terminal.at s at R
  exact R.trans L.symm
theorem meet (w h b : Nat) (E : 3*w+2=4^h*b)
    (f : PairRow) (fm : f∈ShadowBurdaDyadicOddPort.rows) (s : Nat) (F : 3^(h+1)*b=f.root.at s) :
    orbit (32*w+23) (5+2*h+f.k)=orbit (32*w+23+3) (5+2*h+f.k) := by
  have H := ShadowBurdaDyadicGapMinus10V2.normalize w h b E
  obtain ⟨L,R⟩ := H.1
  rw [F,show 2+3*f.root.at s=3*f.root.at s+2 by omega] at L
  rw [F,show 2+f.root.at s=f.root.at s+2 by omega] at R
  rw [orbit_add,L,orbit_add,R,tailMeet f fm s]
theorem noFive (w h b : Nat) (E : 3*w+2=4^h*b) (fr : Fresh (32*w+23))
    (f : PairRow) (fm : f∈ShadowBurdaDyadicOddPort.rows) (s : Nat)
    (F : 3^(h+1)*b=f.root.at s) (OK : TailOK f (h%5)) : NoFive (32*w+23) := by
  intro k c q clk A B P
  have C := type c q P
  have H := ShadowBurdaDyadicGapMinus10V2.normalize w h b E
  by_cases Z : k=0
  · subst k
    change 32*w+23=q at A
    change 32*w+23+3=q+c at B
    rw [show c=3 by omega,←A] at P
    exact notPaid0 w fr P
  · by_cases T : k≤5+2*h
    · have lo : 5≤k := by omega
      have K := H.2 (k-5) (by omega)
      rw [show 5+(k-5)=k by omega,A,B] at K
      omega
    · let j:=k-(5+2*h)
      have I : k=5+2*h+j := by dsimp [j]; omega
      obtain ⟨L,R⟩ := H.1
      rw [F,show 2+3*f.root.at s=3*f.root.at s+2 by omega] at L
      rw [F,show 2+f.root.at s=f.root.at s+2 by omega] at R
      rw [I,orbit_add,L] at A
      rw [I,orbit_add,R] at B
      by_cases J : j<f.k
      · have K : (2*(h%5)+j)%5=0 := by omega
        exact OK s j J K c q C A B
      · have M := tailMeet f fm s
        rw [show j=f.k+(j-f.k) by omega,orbit_add,M] at A
        rw [show j=f.k+(j-f.k) by omega,orbit_add] at B
        omega
end ShadowBurdaDyadicGapMinus10Tail
