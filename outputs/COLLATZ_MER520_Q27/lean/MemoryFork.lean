import MemoryBridge
import MemoryPeriod
namespace MemoryRecord
open TerrasClock (orbit orbit_add oddCount)
open CollatzCharacterBridge.CoberturaInverted
open R370GlobalLeastHard (Hard)
set_option maxHeartbeats 1500000

def Critical (i b : Nat) : Prop :=
  16*i < 9*(b+1) ∧ 131072 ≤ b ∧ (∀ j, b ≤ orbit b j) ∧
  ∀ n : Nat, 0<n → 306*n < 485*oddCount b n

def LongCycle (i : Nat) : Prop :=
  ∃ t q, Critical i (orbit (Y i) t) ∧ orbit (orbit (Y i) t) q = orbit (Y i) t ∧
        1539 ≤ q ∧ 971 ≤ oddCount (orbit (Y i) t) q

def Escape (i : Nat) : Prop :=
  (∀ a b, a < b → orbit (Y i) a ≠ orbit (Y i) b) ∧
  ∀ B, ∃ t, B < orbit (Y i) t ∧ Critical i (orbit (Y i) t)

theorem beyond16 {i m : Nat} (hm : 4 ≤ m) (phase : m%6=4) (entry : 9*i+7=2^m)
    (small : ∀ j < i, ¬Hard j) (bad : Hard i) : 22 ≤ m := by
  by_cases big : 22 ≤ m
  · exact big
  have casesM : m=4 ∨ m=10 ∨ m=16 := by omega
  exfalso
  rcases casesM with rfl|rfl|rfl
  · have eq : i=1 := by omega
    subst i; exact four small bad
  · have eq : i=113 := by omega
    subst i; exact ten small bad
  · have eq : i=7281 := by omega
    subst i; exact sixteen small bad

/-- Uniform consequence for every suffix of a least obstruction.
    The minimum of the suffix is used only in this necessary-condition proof. -/
theorem suffix {i m : Nat} (hm : 4 ≤ m) (phase : m%6=4) (entry : 9*i+7=2^m)
    (small : ∀ j < i, ¬Hard j) (bad : Hard i) (s : Nat) :
    ∃ t, s ≤ t ∧ Critical i (orbit (Y i) t) := by
  have big := beyond16 hm phase entry small bad
  have huge : 4194304 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) big
  obtain ⟨u,_,off,low,_,strong⟩ :=
    persistent (k:=s) hm entry rfl (by omega) small bad
  refine ⟨s+u,by omega,?_⟩
  rw [orbit_add]
  exact ⟨off,by omega,low,strong big⟩

theorem fork {i m : Nat} (hm : 4 ≤ m) (phase : m%6=4) (entry : 9*i+7=2^m)
    (small : ∀ j < i, ¬Hard j) (bad : Hard i) : LongCycle i ∨ Escape i := by
  by_cases rep : ∃ s t, s<t ∧ orbit (Y i) s=orbit (Y i) t
  · left
    obtain ⟨s,t,lt,e⟩ := rep
    obtain ⟨u,le,crit⟩ := suffix hm phase entry small bad s
    have loop : orbit (orbit (Y i) u) (t-s)=orbit (Y i) u := by
      rw [←orbit_add, show u+(t-s)=t+(u-s) by omega,orbit_add,←e,←orbit_add]
      exact congrArg (orbit (Y i)) (by omega)
    obtain ⟨bound,odds⟩ := period_bound crit.2.1 crit.2.2.1 (by omega : 0<t-s) loop
    exact ⟨u,t-s,crit,loop,bound,odds⟩
  · right
    refine ⟨fun a b lt e => rep ⟨a,b,lt,e⟩,?_⟩
    intro B
    obtain ⟨s,high⟩ := (above_or_repeat (v:=Y i) B).resolve_left rep
    obtain ⟨t,le,crit⟩ := suffix hm phase entry small bad s
    exact ⟨t,high _ le,crit⟩

theorem close_if {i m : Nat} (hm : 4 ≤ m) (phase : m%6=4) (entry : 9*i+7=2^m)
    (nc : ¬ LongCycle i) (ne : ¬ Escape i) (small : ∀ j < i, ¬Hard j) : ¬ Hard i :=
  fun bad => (fork hm phase entry small bad).elim nc ne

end MemoryRecord
