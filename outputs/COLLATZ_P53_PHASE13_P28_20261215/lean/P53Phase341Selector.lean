import P53Phase341Routes0

namespace P53Phase341
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (U)
open P53Flex (a)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- 288 = 32 * 9. The ternary refinement is on the original quotient. -/
theorem cover (q : Nat) :
    q%6=0 ∨
    q%6=2 ∨
    q%6=4 ∨
    q%4=3 ∨
    q%8=5 ∨
    q%16=1 ∨
    q%96=9 ∨
    q%96=41 ∨
    q%96=73 ∨
    q%96=25 ∨
    q%96=57 ∨
    q%288=89 ∨
    q%288=185 ∨
    q%288=281 := by
  have residues : ∀ x : Fin 288,
    x.val%6=0 ∨
    x.val%6=2 ∨
    x.val%6=4 ∨
    x.val%4=3 ∨
    x.val%8=5 ∨
    x.val%16=1 ∨
    x.val%96=9 ∨
    x.val%96=41 ∨
    x.val%96=73 ∨
    x.val%96=25 ∨
    x.val%96=57 ∨
    x.val%288=89 ∨
    x.val%288=185 ∨
    x.val%288=281 := by
    decide +kernel
  have h := residues ⟨q%288, Nat.mod_lt _ (by decide)⟩
  change (q%288)%6=0 ∨
    (q%288)%6=2 ∨
    (q%288)%6=4 ∨
    (q%288)%4=3 ∨
    (q%288)%8=5 ∨
    (q%288)%16=1 ∨
    (q%288)%96=9 ∨
    (q%288)%96=41 ∨
    (q%288)%96=73 ∨
    (q%288)%96=25 ∨
    (q%288)%96=57 ∨
    (q%288)%288=89 ∨
    (q%288)%288=185 ∨
    (q%288)%288=281 at h
  rw [Nat.mod_mod_of_dvd q (show 6 ∣ 288 by decide),
      Nat.mod_mod_of_dvd q (show 4 ∣ 288 by decide),
      Nat.mod_mod_of_dvd q (show 8 ∣ 288 by decide),
      Nat.mod_mod_of_dvd q (show 16 ∣ 288 by decide),
      Nat.mod_mod_of_dvd q (show 96 ∣ 288 by decide),
      Nat.mod_mod_of_dvd q (show 288 ∣ 288 by decide)] at h
  exact h

theorem allRoutes (q : Nat) (ih : Local (341+2048*q)) :
    Transfer (341+2048*q) := by
  rcases cover q with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : 341+2048*q=341+12288*(q/6) := by omega
    rw [eq] at ih ⊢
    exact row0mod6 (q/6) ih
  · have eq : 341+2048*q=4437+12288*(q/6) := by omega
    rw [eq] at ih ⊢
    exact row2mod6 (q/6) ih
  · have eq : 341+2048*q=8533+12288*(q/6) := by omega
    rw [eq] at ih ⊢
    exact row4mod6 (q/6) ih
  · have eq : 341+2048*q=6485+8192*(q/4) := by omega
    rw [eq] at ih ⊢
    exact row3mod4 (q/4) ih
  · have eq : 341+2048*q=10581+16384*(q/8) := by omega
    rw [eq] at ih ⊢
    exact row5mod8 (q/8) ih
  · have eq : 341+2048*q=2389+32768*(q/16) := by omega
    rw [eq] at ih ⊢
    exact row1mod16 (q/16) ih
  · have eq : 341+2048*q=18773+196608*(q/96) := by omega
    rw [eq] at ih ⊢
    exact row9mod96 (q/96) ih
  · have eq : 341+2048*q=84309+196608*(q/96) := by omega
    rw [eq] at ih ⊢
    exact row41mod96 (q/96) ih
  · have eq : 341+2048*q=149845+196608*(q/96) := by omega
    rw [eq] at ih ⊢
    exact row73mod96 (q/96) ih
  · have eq : 341+2048*q=51541+196608*(q/96) := by omega
    rw [eq] at ih ⊢
    exact row25mod96 (q/96) ih
  · have eq : 341+2048*q=117077+196608*(q/96) := by omega
    rw [eq] at ih ⊢
    exact row57mod96 (q/96) ih
  · have eq : 341+2048*q=182613+589824*(q/288) := by omega
    rw [eq] at ih ⊢
    exact row89mod288 (q/288) ih
  · have eq : 341+2048*q=379221+589824*(q/288) := by omega
    rw [eq] at ih ⊢
    exact row185mod288 (q/288) ih
  · have eq : 341+2048*q=575829+589824*(q/288) := by omega
    rw [eq] at ih ⊢
    exact row281mod288 (q/288) ih

/-- Includes indices before the first term of the former n-parametrisation. -/
theorem transferPhase (i : Nat) (phase : i%2048=341) (ih : Local i) :
    Transfer i := by
  have eq : i = 341+2048*(i/2048) := by omega
  rw [eq] at ih ⊢
  exact allRoutes (i/2048) ih

theorem fromSources (src : Sources) (i : Nat) (phase : i%2048=341) :
    Transfer i :=
  transferPhase i phase (ofSources src i)

/-- Only admitted calls, all outside both supports. -/
theorem fromExterior
    (ext : ∀ j, U j → j%32 ≠ 3 → j%2048 ≠ 341 → Transfer j)
    (i : Nat) (phase : i%2048=341) : Transfer i :=
  transferPhase i phase (fun j hj h3 h341 _ => ext j hj h3 h341)

/-- The old producer follows with no restriction on n. -/
theorem allN (src : Sources) (n : Nat) : Transfer (a n) :=
  fromSources src _ (P53Flex.phase341 n)

private theorem live341 {i : Nat} (phase : i%2048=341) (hs : P53Three.Safe i) :
    U i := by
  apply P53Three.uOfSafe hs
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    cases pre <;> omega
  · rintro ⟨_,_,_,_,_,row,_,_,_⟩
    cases row <;> unfold A11Favorable.a at phase <;> omega

/-- This gain is outside the entire former producer, including all
    of N1, N65, N17, and N81. -/
theorem live8533 (t : Nat) :
    U (8533+589824*t) ∧ (8533+589824*t)%2048=341 ∧
    (8533+589824*t)%32≠3 ∧ ∀ n : Nat, 8533+589824*t ≠ a n := by
  have hp : (8533+589824*t)%2048=341 := by omega
  refine ⟨live341 hp ?_, hp, by omega, ?_⟩
  · exact P53Three.affineSafe 8533 589824 t (by unfold P53Three.AffineSafe; decide)
  · intro n
    unfold a
    omega

theorem example8533 (src : Sources) : Transfer 8533 :=
  fromSources src 8533 (by decide)

end P53Phase341
