import Coarse
namespace R370Direct142
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def cylinder : Prog := ⟨6631764529831030554361900716978229867372049596293, 3^13 * 2^142⟩
def terminal : Prog := ⟨58606911615401475234794188545016089509338361, 3^92⟩
def origin (r : Nat) := cylinder.at r
abbrev Prior := R370O2Band85.Updated
def Cut (i : Nat) := ∃ r : Nat, i=origin r
def Updated (i : Nat) := Prior i ∨ Cut i
def Remaining := Rest Updated

theorem form (r : Nat) : origin r=K2LocalHistory.J (2^94*(382+512*r)) := by
  unfold origin cylinder Prog.at K2LocalHistory.J
  ring

theorem injective : Function.Injective origin := by
  intro r s h
  unfold origin cylinder Prog.at at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < (3:Nat)^13*2^142) (Nat.add_left_cancel h)

theorem physical (r : Nat) :
    orbit (X (origin r)) 142=terminal.at r ∧ orbit (Y (origin r)) 142=terminal.at r := by
  constructor
  · simpa only [xp_at,origin] using meet_sound (xp cylinder) 142 terminal 0 (by decide +kernel) r
  · simpa only [yp_at,origin] using meet_sound (yp cylinder) 142 terminal 0 (by decide +kernel) r

theorem pay (r : Nat) : Transfer (origin r) := by
  intro hx
  have E := (converges_shift (X (origin r)) 142).mpr hx
  rw [(physical r).1, ←(physical r).2] at E
  exact (converges_shift (Y (origin r)) 142).mp E

theorem everyFresh (r : Nat) : LiveNow (origin r) ∧ ¬Prior (origin r) := by
  rw [form]
  exact (K2LocalHistory.residual _).mpr (fun h => K2Reserve.free (382+512*r) (.inr (.inr h)))

theorem preserve_all_cuts (i : Nat) (old : Prior i) : Updated i := .inl old

theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Cut i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · rintro ⟨r,rfl⟩
    exact ⟨(everyFresh r).1,(everyFresh r).2,.inr ⟨r,rfl⟩⟩

theorem delta_progression (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔
    ∃ r : Nat, i=6631764529831030554361900716978229867372049596293 +
      8888647746789234669720662740900888415324803694592*r := exact_delta i

theorem residual_iff (i : Nat) :
    (LiveNow i ∧ ¬Updated i) ↔ (LiveNow i ∧ ¬Prior i) ∧ ¬Cut i := by
  constructor
  · exact fun ⟨live,out⟩ => ⟨⟨live,fun p => out (.inl p)⟩,fun h => out (.inr h)⟩
  · exact fun ⟨⟨live,out⟩,off⟩ => ⟨live,fun h => h.elim out off⟩

theorem witness :
    LiveNow (origin 0) ∧ ¬Prior (origin 0) ∧ Updated (origin 0) :=
  (exact_delta _).mpr ⟨0,rfl⟩

theorem restore (rem : Remaining) : R370O2Band85.Remaining := by
  intro i live out
  by_cases hit : Cut i
  · obtain ⟨r,rfl⟩ := hit
    exact pay r
  · exact rem i live (fun h => h.elim out hit)

theorem remaining_iff : R370O2Band85.Remaining ↔ Remaining :=
  ⟨fun rem i live out => rem i live (fun h => out (.inl h)),restore⟩

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370O2Band85.convergence_iff_remaining.trans remaining_iff
end R370Direct142
