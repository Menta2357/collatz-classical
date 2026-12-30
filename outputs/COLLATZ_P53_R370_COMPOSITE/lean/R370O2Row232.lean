import O2Physical232
import O2History232
import O2Odd232
import O2Reserve232

/-! Local delta on R370Direct64SwapDelta. The only use of the reduced
exterior in the backwards direction is at the retained leaf. -/
namespace R370O2Row232
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge (LiveNow Rest)
open P53Balance (NewDown)
open R370Y58Height (aPhase jPhase)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Prior := R370Direct64SwapDelta.Updated
def Cut (j : Nat) : Prop := ∃ r : Nat, j = origin r
def Updated (j : Nat) : Prop := Prior j ∨ Cut j
def Remaining : Prop := Rest Updated

private theorem current (j : Nat) (phase : j%2048=1023 ∨ j%2048=569)
    (trit : j%54=27 ∨ j%54=1)
    (exclusive : j%4=3 ∨ j%3=1)
    (odd : ¬R370OddTernaryInverseActive.Cut j)
    (res : ¬R370ReserveShiftedSeedActive.Cut j) : LiveNow j ∧ ¬Prior j := by
  have mid := O2History232.middleNo j (by clear odd res phase; omega)
  have noA : j%2048≠1021 := by rcases phase with hp|hp <;> rw [hp] <;> decide
  have noJ : j%2048≠1925 := by rcases phase with hp|hp <;> rw [hp] <;> decide
  obtain ⟨live,old⟩ := O2History232.freshScale2 phase trit exclusive
  refine ⟨live,?_⟩
  rintro ((((((((o|o1)|o2)|o3)|⟨u,eu⟩)|⟨v,ev⟩)|⟨x,ex⟩)|cyl)|⟨k,hk,h⟩)
  · exact old o
  · exact odd o1
  · exact mid o2
  · exact res o3
  · change j=R370Y58Height.a.at (4*R370Y58AP62.r u) at eu
    apply noA
    rw [eu,aPhase]
  · change j=R370Y58Height.a.at (4*R370Y58ReverseM5.r v) at ev
    apply noA
    rw [ev,aPhase]
  · change j=R370Y58Height.j.at (4*R370Y58ReverseM5.r x) at ex
    apply noJ
    rw [ex,jPhase]
  · change j%2^64=12912848999676903301 at cyl
    have H := congrArg (fun n : Nat => n%2048) cyl
    change (j%2^64)%2048=12912848999676903301%2048 at H
    rw [Nat.mod_mod_of_dvd _ (by decide : 2048 ∣ 2^64)] at H
    exact noJ H
  · have H := congrArg (fun n : Nat => n%2048) (R370Direct64Tower.onSwap hk h)
    change (j%2^64)%2048=3689476962822127493%2048 at H
    rw [Nat.mod_mod_of_dvd _ (by decide : 2048 ∣ 2^64)] at H
    exact noJ H

theorem originFresh (r : Nat) : LiveNow (origin r) ∧ ¬Prior (origin r) := by
  obtain ⟨ph,_,tr,_,modI,_⟩ := residues r
  apply current _ (.inl ph) (.inl tr) (.inl (by omega))
  · exact O2Odd232.noI _ modI
  · obtain ⟨x,y⟩ := originCuts (param r)
    exact O2Reserve232.noCut _ _ 40 (.inr rfl) (center_mod r) x y

theorem separate (r : Nat) : ¬Cut (source r) := by
  rintro ⟨s,e⟩
  have p := (residues r).2.1
  rw [e,(residues s).1] at p
  contradiction

theorem sourceRetained (r : Nat) : LiveNow (source r) ∧ ¬Updated (source r) := by
  obtain ⟨_,ph,_,tr,_,_⟩ := residues r
  have odd : ¬R370OddTernaryInverseActive.Cut (source r) :=
    O2Odd232.noD (R370O2Bridge127.w (n (param r))) (by unfold R370O2Bridge127.w; omega)
  obtain ⟨x,y⟩ := leafCuts (param r)
  have reserve := O2Reserve232.noCut (source r) _ 10 (.inl rfl) (center_mod r) x y
  have H := current _ (.inr ph) (.inr tr) (.inr (by clear odd x y reserve; omega)) odd reserve
  exact ⟨H.1,fun h => h.elim H.2 (separate r)⟩

theorem priced (r : Nat) : NewDown (origin r) (source r) := price (param r)

theorem localPay (r : Nat)
    (lower : ∀ j, LiveNow j → ¬Updated j → NewDown (origin r) j → Transfer j) :
    Transfer (origin r) :=
  fromLeaf (param r) (lower _ (sourceRetained r).1 (sourceRetained r).2 (priced r))

theorem transferFamily (rem : Remaining) (r : Nat) : Transfer (origin r) :=
  localPay r (fun j live out _ => rem j live out)

theorem restore (rem : Remaining) : R370Direct64SwapDelta.Remaining := by
  intro j live old
  by_cases hit : Cut j
  · obtain ⟨r,rfl⟩ := hit
    exact transferFamily rem r
  · exact rem j live (fun h => h.elim old hit)

theorem remaining_iff : R370Direct64SwapDelta.Remaining ↔ Remaining :=
  ⟨fun rem j live out => rem j live (fun h => out (.inl h)), restore⟩

theorem exact_delta (j : Nat) : (LiveNow j ∧ ¬Prior j ∧ Updated j) ↔ Cut j := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · rintro ⟨r,rfl⟩
    exact ⟨(originFresh r).1,(originFresh r).2,.inr ⟨r,rfl⟩⟩

theorem delta_progression (j : Nat) : (LiveNow j ∧ ¬Prior j ∧ Updated j) ↔
    ∃ r : Nat, j=127246049716456890702229208635703679808777815977118027762687+3^8*2^186*r := by
  rw [exact_delta]
  constructor
  · rintro ⟨r,h⟩
    exact ⟨r,h.trans (progression r).2.1⟩
  · rintro ⟨r,h⟩
    exact ⟨r,h.trans (progression r).2.1.symm⟩

theorem witness :
    LiveNow (origin 0) ∧ ¬Prior (origin 0) ∧ Updated (origin 0) :=
  (exact_delta _).mpr ⟨0,rfl⟩

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370Direct64SwapDelta.convergence_iff_remaining.trans remaining_iff

end R370O2Row232
