import K2Mer276
import Mer272R

namespace Mer283
open CentralBridge (LiveNow Rest)
open CollatzCharacterBridge.CoberturaInverted (X Transfer)
open TerrasClock (orbit orbit_add shortcut shortcut_odd)
open Mer273 (I J high a q)
open Mer272R (Domain A B keep direct)
set_option maxHeartbeats 800000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

abbrev Prior := K2Mer276.Updated
abbrev Added := Mer272R.Added
def Updated (x : Nat) := Prior x ∨ Added x
def Remaining := Rest Updated

theorem injectiveI : Function.Injective I := by
  intro r s e
  have eq := congrArg (fun i : Nat => 9*i+7) e
  change 9*Pivot259.i (Power263.ap r)+7=9*Pivot259.i (Power263.ap s)+7 at eq
  rw [Height267.book r, Height267.book s] at eq
  have f := Nat.eq_of_mul_eq_mul_left (by decide : 0<2^180) eq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<3^292) (Nat.add_left_cancel f)

private theorem nextStep (z : Nat) (p : z%2048=1137) :
    shortcut (9*(3*z+2)+2)%2=1 ∧ 1<shortcut (9*(3*z+2)+2) := by
  have H := shortcut_odd (by omega : (9*(3*z+2)+2)%2=1)
  constructor <;> omega

theorem at850 {t : Nat} (d : Domain t) :
    orbit (X (B t)) 850%2=1 ∧ 1<orbit (X (B t)) 850 := by
  rw [show 850=849+1 by decide, TerrasClock.orbit_succ, B,
      (Mer273.highHit t).2,Mer273.qForm]
  exact nextStep _ ((Mer273.aPhase t).2.mpr (Mer272R.phase d))

theorem guard850 {v m : Nat} (g : Height267.Guard 399 v m) :
    orbit (X (J (Height267.R 399 v))) 850=2^m := by
  change orbit (X (Pivot259.j (Height267.n 399 v))) (286+(344+Height267.b 399))=2^m
  rw [orbit_add,Pivot259.xHit,Height267.cut]
  exact Eq.symm g

theorem noG {t : Nat} (d : Domain t) : ¬K2Mer276.G (high t) := by
  rintro ⟨h,v,m,hh,e,g⟩
  have H := Mer272R.height d
  unfold A at H
  rw [e] at H
  have u : h=399 := Height267.exactUnique (Height267.exactHeight (Nat.le_of_lt hh) v) H
  subst h
  have f := at850 d
  unfold B at f
  rw [e,guard850 g] at f
  cases m with
  | zero => exact (Nat.lt_irrefl 1) f.2
  | succ m =>
    have even : 2 ∣ 2^(m+1) := Nat.pow_dvd_pow 2 (Nat.succ_pos m)
    exact Nat.zero_ne_one ((Nat.mod_eq_zero_of_dvd even).symm.trans f.1)

theorem excluded {t : Nat} (d : Domain t) : ¬K2Mer276.Eligible (high t) := by
  have H := Mer272R.height d
  unfold A at H
  rintro (g | ⟨v,e⟩ | ⟨v,p,e⟩)
  · exact noG d g
  · rw [e] at H
    exact (by decide : 399≠398) (Height267.exactUnique H (Mer273.lowHeight v))
  · rw [e] at H
    exact (by decide : 399≠400) (Height267.exactUnique H (Mer273.exact400 v p))

theorem fresh {t : Nat} (d : Domain t) : LiveNow (A t) ∧ ¬Prior (A t) := by
  refine ⟨(Mer272R.fresh t).1,?_⟩
  rintro (p | ⟨k,g,e⟩)
  · exact (Mer272R.fresh t).2 p
  · have f : high t=k := injectiveI e
    exact excluded d (by rw [f]; exact g)

theorem retainedB (t : Nat) : LiveNow (B t) ∧ ¬Updated (B t) := by
  have l := K2Mer276.retained (high t)
  refine ⟨l.1,?_⟩
  rintro (old | ⟨u,_,e⟩)
  · exact l.2 old
  · exact K2Mer276.cross (high t) (high u) e

theorem retainedAUX (s : Nat) : LiveNow (a (keep s)) ∧ ¬Updated (a (keep s)) := by
  have l := Mer272R.retainedAUX s
  refine ⟨l.1,?_⟩
  rintro ((old | ⟨k,_,e⟩) | new)
  · exact l.2 (.inl old)
  · exact Mer272R.aCross _ k e
  · exact l.2 (.inr new)

theorem pay (rem : Remaining) {t : Nat} (d : Domain t) : Transfer (A t) := by
  have j := rem _ (retainedB t).1 (retainedB t).2
  rcases d with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · exact Mer272R.routeKeep s (rem _ (retainedAUX s).1 (retainedAUX s).2) j
  · exact Mer272R.routeDirect s j

theorem restore (rem : Remaining) : K2Mer276.Remaining := by
  intro x live off
  by_cases h : Added x
  · obtain ⟨_,d,rfl⟩ := h
    exact pay rem d
  · exact rem x live (fun e => e.elim off h)

theorem remaining_iff : K2Mer276.Remaining ↔ Remaining :=
  ⟨fun rem x live off => rem x live (fun h => off (.inl h)),restore⟩

theorem exact_delta (x : Nat) : (LiveNow x ∧ ¬Prior x ∧ Updated x) ↔ Added x := by
  constructor
  · exact fun ⟨_,off,h⟩ => h.resolve_left off
  · rintro ⟨t,d,rfl⟩
    exact ⟨(fresh d).1,(fresh d).2,.inr ⟨t,d,rfl⟩⟩

end Mer283
