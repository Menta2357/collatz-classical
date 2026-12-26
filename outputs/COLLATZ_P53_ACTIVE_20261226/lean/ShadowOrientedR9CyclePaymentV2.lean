import ShadowOrientedNegativeTailResidualFour214V2
namespace ShadowOrientedR9CyclePaymentV2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual Phase85Unweighted TerrasClock CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 2000000

def NoPay (n B : Nat) : Prop :=
  (∀ j, X j=n → B≤score j true) ∧ (∀ j, Y j=n → B≤score j false)

theorem noMod3 {n B : Nat} (h : n%3≠2) : NoPay n B := by
  constructor
  · intro j E
    unfold X at E
    omega
  · intro j E
    unfold Y at E
    omega

theorem noLarge {n B : Nat} (h : B≤3*n) : NoPay n B := by
  constructor
  · intro j E
    unfold score
    simp only [if_true]
    split <;> omega
  · intro j E
    unfold score
    simp only [Bool.false_eq_true,if_false]
    split <;> omega

theorem phase0 (t : Nat) : orbit (16367+16384*t) 0=16367+16384*t := by
  exact meet_sound ⟨16367,16384⟩ 0 ⟨16367,16384⟩ 0 (by decide +kernel) t

theorem phase1 (t : Nat) : orbit (16367+16384*t) 1=24551+24576*t := by
  exact meet_sound ⟨16367,16384⟩ 1 ⟨24551,24576⟩ 0 (by decide +kernel) t

theorem phase2 (t : Nat) : orbit (16367+16384*t) 2=36827+36864*t := by
  exact meet_sound ⟨16367,16384⟩ 2 ⟨36827,36864⟩ 0 (by decide +kernel) t

theorem phase3 (t : Nat) : orbit (16367+16384*t) 3=55241+55296*t := by
  exact meet_sound ⟨16367,16384⟩ 3 ⟨55241,55296⟩ 0 (by decide +kernel) t

theorem phase4 (t : Nat) : orbit (16367+16384*t) 4=82862+82944*t := by
  exact meet_sound ⟨16367,16384⟩ 4 ⟨82862,82944⟩ 0 (by decide +kernel) t

theorem phase5 (t : Nat) : orbit (16367+16384*t) 5=41431+41472*t := by
  exact meet_sound ⟨16367,16384⟩ 5 ⟨41431,41472⟩ 0 (by decide +kernel) t

theorem phase6 (t : Nat) : orbit (16367+16384*t) 6=62147+62208*t := by
  exact meet_sound ⟨16367,16384⟩ 6 ⟨62147,62208⟩ 0 (by decide +kernel) t

theorem phase7 (t : Nat) : orbit (16367+16384*t) 7=93221+93312*t := by
  exact meet_sound ⟨16367,16384⟩ 7 ⟨93221,93312⟩ 0 (by decide +kernel) t

theorem phase8 (t : Nat) : orbit (16367+16384*t) 8=139832+139968*t := by
  exact meet_sound ⟨16367,16384⟩ 8 ⟨139832,139968⟩ 0 (by decide +kernel) t

theorem phase9 (t : Nat) : orbit (16367+16384*t) 9=69916+69984*t := by
  exact meet_sound ⟨16367,16384⟩ 9 ⟨69916,69984⟩ 0 (by decide +kernel) t

theorem phase10 (t : Nat) : orbit (16367+16384*t) 10=34958+34992*t := by
  exact meet_sound ⟨16367,16384⟩ 10 ⟨34958,34992⟩ 0 (by decide +kernel) t

theorem phase11 (t : Nat) : orbit (16367+16384*t) 11=17479+17496*t := by
  exact meet_sound ⟨16367,16384⟩ 11 ⟨17479,17496⟩ 0 (by decide +kernel) t

theorem phaseZero (t B : Nat) (h : (8192*(t+1))%3≠2) :
    NoPay (orbit (16367+16384*t) 0) B := by
  rw [phase0]
  apply noMod3
  omega

theorem phaseOne (t v : Nat) (G : v≤8192*(t+1)) (h : (8192*(t+1))%9≠6) :
    NoPay (orbit (16367+16384*t) 1) (12*v-100) := by
  rw [phase1]
  constructor
  · intro j E
    unfold X at E
    have H : j%8192≠5460 := by omega
    unfold score
    simp only [if_true]
    have N : ¬(j%8192=5460 ∧ j%3=2) := by omega
    rw [if_neg N]
    unfold X
    omega
  · intro j E
    unfold Y at E
    omega

theorem large2 (t v : Nat) (G : v≤8192*(t+1)) :
    NoPay (orbit (16367+16384*t) 2) (12*v-100) := by
  rw [phase2]
  exact noLarge (by omega)

theorem large3 (t v : Nat) (G : v≤8192*(t+1)) :
    NoPay (orbit (16367+16384*t) 3) (12*v-100) := by
  rw [phase3]
  exact noLarge (by omega)

theorem large4 (t v : Nat) (G : v≤8192*(t+1)) :
    NoPay (orbit (16367+16384*t) 4) (12*v-100) := by
  rw [phase4]
  exact noLarge (by omega)

theorem large5 (t v : Nat) (G : v≤8192*(t+1)) :
    NoPay (orbit (16367+16384*t) 5) (12*v-100) := by
  rw [phase5]
  exact noLarge (by omega)

theorem large6 (t v : Nat) (G : v≤8192*(t+1)) :
    NoPay (orbit (16367+16384*t) 6) (12*v-100) := by
  rw [phase6]
  exact noLarge (by omega)

theorem large7 (t v : Nat) (G : v≤8192*(t+1)) :
    NoPay (orbit (16367+16384*t) 7) (12*v-100) := by
  rw [phase7]
  exact noLarge (by omega)

theorem large8 (t v : Nat) (G : v≤8192*(t+1)) :
    NoPay (orbit (16367+16384*t) 8) (12*v-100) := by
  rw [phase8]
  exact noLarge (by omega)

theorem large9 (t v : Nat) (G : v≤8192*(t+1)) :
    NoPay (orbit (16367+16384*t) 9) (12*v-100) := by
  rw [phase9]
  exact noLarge (by omega)

theorem large10 (t v : Nat) (G : v≤8192*(t+1)) :
    NoPay (orbit (16367+16384*t) 10) (12*v-100) := by
  rw [phase10]
  exact noLarge (by omega)

/-- For every complete authentic cycle whose scale is V'=8192(t+1),
with V'≥V and R9's ternary guards, no phase can strictly pay either arm
against the original 12V−100 budget. -/
theorem wholeLap (t v k : Nat) (G : v≤8192*(t+1))
    (h3 : (8192*(t+1))%3≠2) (h9 : (8192*(t+1))%9≠6)
    (hk : k<11) :
    NoPay (orbit (16367+16384*t) k) (12*v-100) := by
  have K : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 := by omega
  rcases K with R|R|R|R|R|R|R|R|R|R|R <;> subst k
  · exact phaseZero t _ h3
  · exact phaseOne t v G h9
  · exact large2 t v G
  · exact large3 t v G
  · exact large4 t v G
  · exact large5 t v G
  · exact large6 t v G
  · exact large7 t v G
  · exact large8 t v G
  · exact large9 t v G
  · exact large10 t v G
end ShadowOrientedR9CyclePaymentV2
