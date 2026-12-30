import R370GlobalSync160
namespace R370Async360
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Prior := R370GlobalSync160.Updated
def Meet (h i : Nat) := ∃ s t : Nat, s≤h ∧ t≤h ∧ orbit (X i) s = orbit (Y i) t

def check (h i : Nat) : Bool :=
  (List.range (h+1)).any fun s =>
    (List.range (h+1)).any fun t => decide (orbit (X i) s = orbit (Y i) t)

theorem check_iff (h i : Nat) : check h i = true ↔ Meet h i := by
  simp only [check,List.any_eq_true,List.mem_range,decide_eq_true_eq,Nat.lt_succ_iff]
  constructor
  · rintro ⟨s,hs,t,ht,e⟩
    exact ⟨s,t,hs,ht,e⟩
  · rintro ⟨s,t,hs,ht,e⟩
    exact ⟨s,hs,t,ht,e⟩

def CutAt (h i : Nat) := LiveNow i ∧ ¬Prior i ∧ Meet h i
def UpdatedAt (h i : Nat) := Prior i ∨ CutAt h i
def RemainingAt (h : Nat) := Rest (UpdatedAt h)

theorem direct (h i : Nat) (eq : Meet h i) : Transfer i := by
  intro hx
  obtain ⟨s,t,_,_,eq⟩ := eq
  have E := (converges_shift (X i) s).mpr hx
  rw [eq] at E
  exact (converges_shift (Y i) t).mp E

theorem preserveAt (h i : Nat) (old : Prior i) : UpdatedAt h i := .inl old

theorem deltaAt (h i : Nat) : (LiveNow i ∧ ¬Prior i ∧ UpdatedAt h i) ↔ CutAt h i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · exact fun hit => ⟨hit.1,hit.2.1,.inr hit⟩

theorem residualAt (h i : Nat) : (LiveNow i ∧ ¬UpdatedAt h i) ↔
    (LiveNow i ∧ ¬Prior i) ∧ ¬Meet h i := by
  constructor
  · rintro ⟨l,o⟩
    have old : ¬Prior i := fun a=>o (.inl a)
    exact ⟨⟨l,old⟩,fun e=>o (.inr ⟨l,old,e⟩)⟩
  · exact fun ⟨⟨l,o⟩,ne⟩ => ⟨l,fun a=>a.elim o (fun z=>ne z.2.2)⟩

theorem restoreAt (h : Nat) (rem : RemainingAt h) : R370GlobalSync160.Remaining := by
  intro i l o
  by_cases e : Meet h i
  · exact direct h i e
  · exact rem i l ((residualAt h i).mpr ⟨⟨l,o⟩,e⟩).2

theorem iffAt (h : Nat) : R370GlobalSync160.Remaining ↔ RemainingAt h :=
  ⟨fun rem i l o=>rem i l (fun a=>o (.inl a)),restoreAt h⟩

def Cut (i : Nat) := CutAt 360 i
def Updated (i : Nat) := Prior i ∨ Cut i
def Remaining := Rest Updated

theorem pay (i : Nat) (hit : Cut i) : Transfer i := direct 360 i hit.2.2
theorem preserve_all_cuts (i : Nat) (old : Prior i) : Updated i := preserveAt 360 i old
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Cut i := deltaAt 360 i
theorem physical_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔
    (LiveNow i ∧ ¬R370GlobalSync160.Updated i ∧ (∃ s t : Nat, s≤360 ∧ t≤360 ∧ orbit (X i) s = orbit (Y i) t)) := deltaAt 360 i
theorem residual_iff (i : Nat) : (LiveNow i ∧ ¬Updated i) ↔
    (LiveNow i ∧ ¬Prior i) ∧ ¬Meet 360 i := residualAt 360 i
theorem restore (rem : Remaining) : R370GlobalSync160.Remaining := restoreAt 360 rem
theorem remaining_iff : R370GlobalSync160.Remaining ↔ Remaining := iffAt 360
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370GlobalSync160.convergence_iff_remaining.trans remaining_iff

def point : Nat := 134207651250809339781
theorem index_eq : point = R370Cut149.origin 0 := by decide +kernel

theorem before149 : LiveNow point ∧ ¬R370Cut149.Updated point := by
  have ne : orbit (X point) 149 ≠ orbit (Y point) 149 := by decide +kernel
  rw [index_eq] at ne ⊢
  refine ⟨K2LocalHistory.live _,?_⟩
  rintro (old|⟨v,hv,g⟩)
  · exact absurd ((R370Cut149.oldIff 0).mp old) (by decide)
  · have eq : 0=v := R370Cut149.injective hv
    subst v
    exact ne g.1.1

theorem not160 : orbit (X point) 160 ≠ orbit (Y point) 160 := by decide +kernel
theorem fresh : LiveNow point ∧ ¬Prior point :=
  (R370GlobalSync160.residual_iff point).mpr ⟨before149,not160⟩

theorem clocks : orbit (X point) 340=20 ∧ orbit (Y point) 359=20 := by decide +kernel
theorem point_meets : Meet 360 point :=
  ⟨340,359,by decide,by decide,clocks.1.trans clocks.2.symm⟩
theorem witness : LiveNow point ∧ ¬Prior point ∧ Updated point :=
  (exact_delta point).mpr ⟨fresh.1,fresh.2,point_meets⟩
end R370Async360
