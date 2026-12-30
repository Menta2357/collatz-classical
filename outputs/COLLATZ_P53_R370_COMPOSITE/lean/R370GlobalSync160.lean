import R370Cut149
namespace R370GlobalSync160
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Prior := R370Cut149.Updated
def Sync (h i : Nat) := orbit (X i) h = orbit (Y i) h
def CutAt (h i : Nat) := LiveNow i ∧ ¬Prior i ∧ Sync h i
def UpdatedAt (h i : Nat) := Prior i ∨ CutAt h i
def RemainingAt (h : Nat) := Rest (UpdatedAt h)

theorem direct (h i : Nat) (eq : Sync h i) : Transfer i := by
  intro hx
  have E := (converges_shift (X i) h).mpr hx
  unfold Sync at eq
  rw [eq] at E
  exact (converges_shift (Y i) h).mp E

theorem preserveAt (h i : Nat) (old : Prior i) : UpdatedAt h i := .inl old

theorem deltaAt (h i : Nat) : (LiveNow i ∧ ¬Prior i ∧ UpdatedAt h i) ↔ CutAt h i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · exact fun hit => ⟨hit.1,hit.2.1,.inr hit⟩

theorem residualAt (h i : Nat) : (LiveNow i ∧ ¬UpdatedAt h i) ↔
    (LiveNow i ∧ ¬Prior i) ∧ ¬Sync h i := by
  constructor
  · rintro ⟨l,o⟩
    have old : ¬Prior i := fun a=>o (.inl a)
    exact ⟨⟨l,old⟩,fun e=>o (.inr ⟨l,old,e⟩)⟩
  · exact fun ⟨⟨l,o⟩,ne⟩ => ⟨l,fun a=>a.elim o (fun z=>ne z.2.2)⟩

theorem restoreAt (h : Nat) (rem : RemainingAt h) : R370Cut149.Remaining := by
  intro i l o
  by_cases e : Sync h i
  · exact direct h i e
  · exact rem i l ((residualAt h i).mpr ⟨⟨l,o⟩,e⟩).2

theorem iffAt (h : Nat) : R370Cut149.Remaining ↔ RemainingAt h :=
  ⟨fun rem i l o=>rem i l (fun a=>o (.inl a)),restoreAt h⟩

def Cut (i : Nat) := CutAt 160 i
def Updated (i : Nat) := Prior i ∨ Cut i
def Remaining := Rest Updated

theorem pay (i : Nat) (hit : Cut i) : Transfer i := direct 160 i hit.2.2
theorem preserve_all_cuts (i : Nat) (old : Prior i) : Updated i := preserveAt 160 i old
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Cut i := deltaAt 160 i
theorem physical_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔
    (LiveNow i ∧ ¬R370Cut149.Updated i ∧ orbit (X i) 160 = orbit (Y i) 160) := deltaAt 160 i
theorem residual_iff (i : Nat) : (LiveNow i ∧ ¬Updated i) ↔
    (LiveNow i ∧ ¬Prior i) ∧ orbit (X i) 160 ≠ orbit (Y i) 160 := residualAt 160 i
theorem restore (rem : Remaining) : R370Cut149.Remaining := restoreAt 160 rem
theorem remaining_iff : R370Cut149.Remaining ↔ Remaining := iffAt 160
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370Cut149.convergence_iff_remaining.trans remaining_iff

def point : Nat := 52081920391343171892894508381673794309353111429
theorem index_eq : point = R370Cut149.origin 3 := by decide +kernel
theorem at149 : orbit (X point) 149 = 291260625051999314505378514660687112791268 ∧
    orbit (Y point) 149 = 97086875017333104835126171553562370930423 := by decide +kernel
theorem at154 : orbit (X point) 154 = 81917050795874807204637707248318250472545 ∧
    orbit (Y point) 154 = 81917050795874807204637707248318250472545 := by decide +kernel
theorem at160 : orbit (X point) 160 = 103676267413529052868369598236152785754317 ∧
    orbit (Y point) 160 = 103676267413529052868369598236152785754317 := by decide +kernel

theorem fresh : LiveNow point ∧ ¬Prior point := by
  have ne : orbit (X point) 149 ≠ orbit (Y point) 149 := by
    rw [at149.1,at149.2]; decide
  rw [index_eq] at ne ⊢
  refine ⟨K2LocalHistory.live _,?_⟩
  rintro (old|⟨v,hv,g⟩)
  · exact absurd ((R370Cut149.oldIff 3).mp old) (by decide)
  · have eq : 3=v := R370Cut149.injective hv
    subst v
    exact ne g.1.1

theorem witness : LiveNow point ∧ ¬Prior point ∧ Updated point :=
  (exact_delta point).mpr ⟨fresh.1,fresh.2,at160.1.trans at160.2.symm⟩
end R370GlobalSync160
