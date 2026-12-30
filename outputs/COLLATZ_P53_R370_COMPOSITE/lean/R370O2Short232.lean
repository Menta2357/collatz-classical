import R370O2Row232
import R370ShortDelta

/-! Exact transport of the O2 gain over the two short towers.
The two inputs both start from R370Direct64SwapDelta. -/
namespace R370O2Short232
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge (LiveNow Rest)
open P53Balance (NewDown)
open R370O2Row232 (origin source)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Prior := R370ShortDelta.Updated
abbrev Cut := R370O2Row232.Cut
def Updated (i : Nat) : Prop := Prior i ∨ Cut i
def Remaining : Prop := Rest Updated

theorem towerPhase (i : Nat) (hit : R370ShortDelta.Cut i) : i%2048=1925 := by
  obtain ⟨a,k,t⟩ := hit
  have H := congrArg (fun x : Nat => x%2048) (R370ShortDelta.entry50 i t)
  change (i%2^50)%2048=R370ShortExchange.entry a%2048 at H
  rw [Nat.mod_mod_of_dvd _ (by decide : 2048 ∣ 2^50)] at H
  exact H.trans (by cases a <;> decide)

theorem disjoint (i : Nat) (hit : Cut i) : ¬R370ShortDelta.Cut i := by
  obtain ⟨r,rfl⟩ := hit
  intro t
  have H := towerPhase _ t
  rw [(R370O2Row232.residues r).1] at H
  contradiction

theorem originFresh (r : Nat) : LiveNow (origin r) ∧ ¬Prior (origin r) := by
  obtain ⟨live,old⟩ := R370O2Row232.originFresh r
  exact ⟨live,fun h => h.elim old (disjoint _ ⟨r,rfl⟩)⟩

theorem sourceRetained (r : Nat) : LiveNow (source r) ∧ ¬Updated (source r) := by
  obtain ⟨live,out⟩ := R370O2Row232.sourceRetained r
  refine ⟨live,?_⟩
  rintro ((old|tower)|hit)
  · exact out (.inl old)
  · have H := towerPhase _ tower
    rw [(R370O2Row232.residues r).2.1] at H
    contradiction
  · exact out (.inr hit)

theorem priced (r : Nat) : NewDown (origin r) (source r) :=
  R370O2Row232.priced r

theorem localPay (r : Nat)
    (lower : ∀ i, LiveNow i → ¬Updated i → NewDown (origin r) i → Transfer i) :
    Transfer (origin r) :=
  R370O2Row232.fromLeaf (R370O2Row232.param r)
    (lower _ (sourceRetained r).1 (sourceRetained r).2 (priced r))

theorem transferFamily (rem : Remaining) (r : Nat) : Transfer (origin r) :=
  localPay r (fun i live out _ => rem i live out)

theorem preserve_all_cuts (i : Nat) (old : Prior i) : Updated i := .inl old

theorem restore (rem : Remaining) : R370ShortDelta.Remaining := by
  intro i live out
  by_cases hit : Cut i
  · obtain ⟨r,rfl⟩ := hit
    exact transferFamily rem r
  · exact rem i live (fun h => h.elim out hit)

theorem remaining_iff : R370ShortDelta.Remaining ↔ Remaining :=
  ⟨fun rem i live out => rem i live (fun h => out (.inl h)),restore⟩

theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Cut i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · rintro ⟨r,rfl⟩
    exact ⟨(originFresh r).1,(originFresh r).2,.inr ⟨r,rfl⟩⟩

-- The row's gain is exactly the same before and after the short towers.
theorem unchanged (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔
    (LiveNow i ∧ ¬R370Direct64SwapDelta.Updated i ∧ R370O2Row232.Updated i) :=
  (exact_delta i).trans (R370O2Row232.exact_delta i).symm

theorem delta_progression (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔
    ∃ r : Nat, i=127246049716456890702229208635703679808777815977118027762687+3^8*2^186*r :=
  (unchanged i).trans (R370O2Row232.delta_progression i)

theorem residual_iff (i : Nat) :
    (LiveNow i ∧ ¬Updated i) ↔ (LiveNow i ∧ ¬Prior i) ∧ ¬Cut i := by
  constructor
  · exact fun ⟨live,out⟩ => ⟨⟨live,fun p => out (.inl p)⟩,fun h => out (.inr h)⟩
  · exact fun ⟨⟨live,out⟩,off⟩ => ⟨live,fun h => h.elim out off⟩

theorem combined_delta (i : Nat) :
    (LiveNow i ∧ ¬R370Direct64SwapDelta.Updated i ∧ Updated i) ↔
    R370ShortDelta.Added i ∨ Cut i := by
  constructor
  · rintro ⟨live,out,((old|tower)|hit)⟩
    · exact (out old).elim
    · exact .inl ⟨live,out,tower⟩
    · exact .inr hit
  · rintro (⟨live,out,tower⟩|⟨r,rfl⟩)
    · exact ⟨live,out,.inl (.inr tower)⟩
    · exact ⟨(R370O2Row232.originFresh r).1,(R370O2Row232.originFresh r).2,.inr ⟨r,rfl⟩⟩

theorem remaining_from_7ee : R370Direct64SwapDelta.Remaining ↔ Remaining :=
  R370ShortDelta.remaining_iff.trans remaining_iff

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370ShortDelta.convergence_iff_remaining.trans remaining_iff

theorem witness : LiveNow (origin 0) ∧ ¬Prior (origin 0) ∧ Updated (origin 0) :=
  (exact_delta _).mpr ⟨0,rfl⟩

end R370O2Short232
