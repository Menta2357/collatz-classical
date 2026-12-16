import P53N1Routes0

namespace P53N1

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (IH U)
open P53Flex (a)
open P53N17 (Local ofIH)

set_option maxHeartbeats 3000000

/-- Six disjoint routes. The two even cases only need the low two bits. -/
private theorem cover (r : Nat) :
    r%4=0 ∨ r%4=2 ∨ r%8=1 ∨ r%8=3 ∨ r%8=5 ∨ r%8=7 := by
  have residues : ∀ x : Fin 8, x.val%4=0 ∨ x.val%4=2 ∨ x.val%8=1 ∨ x.val%8=3 ∨ x.val%8=5 ∨ x.val%8=7 := by
    decide +kernel
  have h := residues ⟨r%8, Nat.mod_lt _ (by decide)⟩
  change (r%8)%4=0 ∨ (r%8)%4=2 ∨ (r%8)%8=1 ∨ (r%8)%8=3 ∨ (r%8)%8=5 ∨ (r%8)%8=7 at h
  rw [Nat.mod_mod_of_dvd r (show 4 ∣ 8 by decide),
      Nat.mod_mod_of_dvd r (show 8 ∣ 8 by decide)] at h
  exact h

theorem allRoutes (r : Nat) (ih : Local (477525+4194304*r)) :
    Transfer (477525+4194304*r) := by
  rcases cover r with h|h|h|h|h|h
  · have eq : 477525+4194304*r=477525+16777216*(r/4) := by omega
    rw [eq] at ih ⊢
    exact row0mod4 (r/4) ih
  · have eq : 477525+4194304*r=8866133+16777216*(r/4) := by omega
    rw [eq] at ih ⊢
    exact row2mod4 (r/4) ih
  · have eq : 477525+4194304*r=4671829+33554432*(r/8) := by omega
    rw [eq] at ih ⊢
    exact row1mod8 (r/8) ih
  · have eq : 477525+4194304*r=13060437+33554432*(r/8) := by omega
    rw [eq] at ih ⊢
    exact row3mod8 (r/8) ih
  · have eq : 477525+4194304*r=21449045+33554432*(r/8) := by omega
    rw [eq] at ih ⊢
    exact row5mod8 (r/8) ih
  · have eq : 477525+4194304*r=29837653+33554432*(r/8) := by omega
    rw [eq] at ih ⊢
    exact row7mod8 (r/8) ih

/-- For every r, the recurrence only needs strict subgoals outside the
    full phase 341 and outside 3 mod 32, each compared with the same a. -/
theorem n1restricted (r : Nat) (ih : Local (a (1+128*r))) :
    Transfer (a (1+128*r)) := by
  have eq : a (1+128*r)=477525+4194304*r := by unfold a; omega
  rw [eq] at ih ⊢
  exact allRoutes r ih

theorem n1mod128 (r : Nat) (ih : IH (a (1+128*r))) :
    Transfer (a (1+128*r)) :=
  n1restricted r (ofIH ih)

/-- The three candidate families have pairwise different n modulo 128.
    The sources never require either sibling. -/
theorem separate (r s : Nat) :
    a (1+128*r) ≠ a (17+64*s) ∧ a (1+128*r)%32 ≠ 3 := by
  unfold a
  omega

private theorem live341 {i : Nat} (phase : i%2048=341) (hs : P53Three.Safe i) :
    U i := by
  apply P53Three.uOfSafe hs
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    cases pre <;> omega
  · rintro ⟨_,_,_,_,_,row,_,_,_⟩
    cases row <;> unfold A11Favorable.a at phase <;> omega

/-- A live progression outside all three prior direct-meeting guards. -/
theorem live0 (t : Nat) :
    U (a (1+128*(13824*t))) ∧
    (13824*t)%128 ≠ 119 ∧ (13824*t)%256 ≠ 23 ∧
    (13824*t)%512 ≠ 179 := by
  refine ⟨live341 (P53Flex.phase341 _) ?_, by omega, by omega, by omega⟩
  rw [show a (1+128*(13824*t))=477525+57982058496*t by unfold a; omega]
  exact P53Three.affineSafe 477525 57982058496 t (by unfold P53Three.AffineSafe; decide)

theorem example0 (ih : IH 477525) : Transfer 477525 := by
  exact n1mod128 0 ih

end P53N1
