import Mer503
import Mer389

namespace Mer504
open TerrasClock (orbit shortcut shortcut_even shortcut_odd)
open CollatzCharacterBridge.CoberturaInverted
open Mer389 (Least)
open Mer501 (n P)

theorem positive {z : Nat} (hz : 0<z) (s : Nat) : 0<orbit z s := by
  induction s with
  | zero => exact hz
  | succ s ih =>
    rw [orbit]
    rcases Nat.mod_two_eq_zero_or_one (orbit z s) with e|e
    · have := shortcut_even e
      omega
    · have := shortcut_odd e
      omega

theorem pullback {N i z m s : Nat} (least : Least N) (hz : 0<z)
    (price : i≤N^m) (hit : (orbit z s)^m<i) : Converges z := by
  have small : orbit z s<N := Nat.lt_of_not_ge fun ge =>
    Nat.not_lt_of_ge (Nat.le_trans price (Nat.pow_le_pow_left ge m)) hit
  exact (converges_shift z s).mp (least.below _ (positive hz s) small)

variable {N i m : Nat}

theorem close (least : Least N) (pos : 0<i) (level : 38≤n i.log2)
    (hm : 1≤m) (fit : 2*m≤2^n i.log2) (price : i≤N^m) (good : P i=false) :
    Converges i ∧ Converges (3*i+2) ∧ Converges (27*i+20) := by
  obtain ⟨_,_,all⟩ := Mer503.terminal pos level good
  obtain ⟨a,b,c⟩ := all m hm fit
  exact ⟨pullback least pos price a, pullback least (by omega) price b,
    pullback least (by omega) price c⟩

theorem exceptional (least : Least N) (pos : 0<i) (level : 38≤n i.log2)
    (hm : 1≤m) (fit : 2*m≤2^n i.log2) (price : i≤N^m)
    (bad : ¬Converges i ∨ ¬Converges (3*i+2) ∨ ¬Converges (27*i+20)) :
    P i=true := by
  cases h : P i with
  | true => rfl
  | false =>
    obtain ⟨a,b,c⟩ := close least pos level hm fit price h
    rcases bad with f|f|f
    · exact (f a).elim
    · exact (f b).elim
    · exact (f c).elim

theorem minimum (least : Least N) (level : 38≤n N.log2) : P N=true := by
  have fit : 2*1≤2^n N.log2 :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤n N.log2)
  exact exceptional least least.pos level (by decide : 1≤1) fit (by simp) (.inl least.bad)

theorem firstFail (least : Least N) (pos : 0<i) (level : 38≤n i.log2)
    (hm : 1≤m) (fit : 2*m≤2^n i.log2) (price : i≤N^m)
    (fail : First340.FirstFail i) : P i=true := by
  cases h : P i with
  | true => rfl
  | false =>
    have c := close least pos level hm fit price h
    exact (fail.1 (fun _ => c.2.2)).elim

end Mer504
