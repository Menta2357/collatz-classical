import P53N65Routes0

namespace P53N65

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (IH U)
open P53Flex (a)
open P53N17 (Local ofIH)

set_option maxHeartbeats 3000000

private theorem cover (r : Nat) :
    r%2=0 ∨ r%4=1 ∨ r%8=3 ∨ r%16=15 ∨ r%32=7 ∨ r%32=23 := by
  have residues : ∀ x : Fin 32, x.val%2=0 ∨ x.val%4=1 ∨ x.val%8=3 ∨ x.val%16=15 ∨ x.val%32=7 ∨ x.val%32=23 := by
    decide +kernel
  have h := residues ⟨r%32, Nat.mod_lt _ (by decide)⟩
  change (r%32)%2=0 ∨ (r%32)%4=1 ∨ (r%32)%8=3 ∨ (r%32)%16=15 ∨ (r%32)%32=7 ∨ (r%32)%32=23 at h
  rw [Nat.mod_mod_of_dvd r (show 2 ∣ 32 by decide),
      Nat.mod_mod_of_dvd r (show 4 ∣ 32 by decide),
      Nat.mod_mod_of_dvd r (show 8 ∣ 32 by decide),
      Nat.mod_mod_of_dvd r (show 16 ∣ 32 by decide),
      Nat.mod_mod_of_dvd r (show 32 ∣ 32 by decide)] at h
  exact h

theorem allRoutes (r : Nat) (ih : Local (2574677+4194304*r)) :
    Transfer (2574677+4194304*r) := by
  rcases cover r with h|h|h|h|h|h
  · have eq : 2574677+4194304*r=2574677+8388608*(r/2) := by omega
    rw [eq] at ih ⊢
    exact row0mod2 (r/2) ih
  · have eq : 2574677+4194304*r=6768981+16777216*(r/4) := by omega
    rw [eq] at ih ⊢
    exact row1mod4 (r/4) ih
  · have eq : 2574677+4194304*r=15157589+33554432*(r/8) := by omega
    rw [eq] at ih ⊢
    exact row3mod8 (r/8) ih
  · have eq : 2574677+4194304*r=65489237+67108864*(r/16) := by omega
    rw [eq] at ih ⊢
    exact row15mod16 (r/16) ih
  · have eq : 2574677+4194304*r=31934805+134217728*(r/32) := by omega
    rw [eq] at ih ⊢
    exact row7mod32 (r/32) ih
  · have eq : 2574677+4194304*r=99043669+134217728*(r/32) := by omega
    rw [eq] at ih ⊢
    exact row23mod32 (r/32) ih

/-- Sources stay off both the 341 and 3 mod 32 supports.
    Down always compares to the original a, independent of the path length. -/
theorem n65restricted (r : Nat) (ih : Local (a (65+128*r))) :
    Transfer (a (65+128*r)) := by
  have eq : a (65+128*r)=2574677+4194304*r := by unfold a; omega
  rw [eq] at ih ⊢
  exact allRoutes r ih

theorem n65mod128 (r : Nat) (ih : IH (a (65+128*r))) :
    Transfer (a (65+128*r)) :=
  n65restricted r (ofIH ih)

/-- Alternative entry point. The caller need only supply exterior sources.
    No induction over the target family is assumed. -/
theorem fromSources (r : Nat)
    (src : ∀ j, P53Weighted.Need j → j%32 ≠ 3 → j%2048 ≠ 341 → Transfer j) :
    Transfer (a (65+128*r)) :=
  n65restricted r (fun j hj h3 h341 _ => src j hj.1 h3 h341)

theorem separate (r s : Nat) :
    a (65+128*r) ≠ a (1+128*s) ∧ a (65+128*r) ≠ a (17+64*s) ∧
    a (65+128*r)%32 ≠ 3 := by
  unfold a
  omega

/-- All instances of the old auxiliary obstruction v=14 mod 16.
    The second conjunct uses the new selector rather than the blocked leaf. -/
theorem repair15 (t : Nat) (ih : Local (a (65+128*(59+64*t)))) :
    (320091+354294*(14+16*t))%32=15 ∧ Transfer (a (65+128*(59+64*t))) :=
  ⟨by omega, n65restricted _ ih⟩

private theorem live341 {i : Nat} (phase : i%2048=341) (hs : P53Three.Safe i) :
    U i := by
  apply P53Three.uOfSafe hs
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    cases pre <;> omega
  · rintro ⟨_,_,_,_,_,row,_,_,_⟩
    cases row <;> unfold A11Favorable.a at phase <;> omega

/-- A live progression with r=59 modulo the full old counting period. -/
theorem live59 (t : Nat) :
    U (a (65+128*(59+7077888*t))) ∧ (59+7077888*t)%262144=59 ∧
    (320091+354294*(14+1769472*t))%32=15 := by
  refine ⟨live341 (P53Flex.phase341 _) ?_, by omega, by omega⟩
  rw [show a (65+128*(59+7077888*t))=250038613+29686813949952*t by unfold a; omega]
  exact P53Three.affineSafe 250038613 29686813949952 t (by unfold P53Three.AffineSafe; decide)

theorem example59 (ih : IH 250038613) : Transfer 250038613 := by
  exact n65mod128 59 ih

end P53N65
