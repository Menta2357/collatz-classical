import Mer297
namespace Mer297
open CentralBridge (LiveNow)
open CollatzCharacterBridge.CoberturaInverted (Transfer)
open Mer273 (I J high q a qForm highBook)
open Mer273.Rest (F win)
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024
private theorem injI {k l : Nat} (eq : I k=I l) : k=l := by
  have E := (Height267.book k).symm.trans
    ((congrArg (fun x : Nat => 9*x+7) eq).trans (Height267.book l))
  exact Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0<3^292)
    (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0<2^180) E))

theorem aux (t : Nat) (ph : t%2048=1494) :
    LiveNow (a t) ∧ ((Meet (a t) ∧ Transfer (a t)) ∨ ¬K2Mer291.Updated (a t)) := by
  have H := Mer273.aPhase t
  apply alternative _ _ (H.2.mpr ph) (by omega)
  unfold a
  exact Nat.le_trans (show 2^100≤(Mer273.q0-2)/3 by decide +kernel) (Nat.le_add_right _ _)

theorem form (t : Nat) (ph : t%2048=1494) :
    q t%2048=1365 := by
  have A := (Mer273.aPhase t).2.mpr ph
  rw [qForm]
  omega

theorem fresh (t : Nat) (ph : t%2048=1494) (off : ¬Mer272R.Domain t) :
    LiveNow (I (high t)) ∧ ¬K2Mer291.Updated (I (high t)) := by
  have Q := form t ph
  have ex : Height267.Exact (399+0) (9*I (high t)+7) := by
    rw [Height267.exactMod, highBook, Nat.add_zero, Nat.pow_succ 2 399,
        Nat.mul_mod_mul_left,show q t%2=1 by omega,Nat.mul_one]
  have big : 2048≤q t := by
    unfold q
    exact Nat.le_trans (show 2048≤Mer273.q0 by decide +kernel) (Nat.le_add_right _ _)
  have f := (Mer273.Rest.fresh (t:=t) (e:=0) (by omega) ex (by
    intro m
    rw [show q t=1365+2^11*(q t/2048) by omega]
    exact Mer273.Rest.nonPower Power261.liftOrbit (K:=11) (i:=1) (x:=1365)
      (by decide) (by decide +kernel) (by omega) m)).1
  have inj (s : Nat) (eq : I (high t)=I (high s)) : t=s :=
    Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0<2^219)
      (Nat.add_left_cancel (injI eq))
  refine ⟨f.1,?_⟩
  rintro ((old | (⟨u,h,e⟩ | ⟨r,s,hr,ne,e⟩)) | ⟨u,h,e⟩)
  · exact f.2 old
  · exact off ((inj u e).symm ▸ h)
  · have eq := inj _ e
    have rr := (Mer273.Rest.success hr ne s).1
    rw [←eq] at rr
    have hr22 : r=22 := by omega
    rw [hr22] at eq
    have rem : win 22 s%2048≠1494 := by
      change (Mer273.Rest.start 113365 25 + 2^25*s)%2048≠1494
      rw [show 2^25*s=2048*(2^14*s) by ring, Nat.add_mul_mod_self_left]
      decide +kernel
    exact rem (by rw [←eq]; exact ph)
  · have no : ¬Mer288.Selected t := by
      unfold Mer288.Selected
      rcases (show t%4096=1494 ∨ t%4096=3542 by omega) with ht|ht <;>
        rw [ht] <;> decide +kernel
    exact no ((inj u e).symm ▸ h)

theorem pay (t : Nat) (ph : t%2048=1494)
    (rem : ∀ x, LiveNow x → ¬K2Mer291.Updated x → x%81≠15 → Transfer x) :
    Transfer (I (high t)) := by
  have A := aux t ph
  have B := K2Mer291.retained (high t)
  apply Mer273.routeHigh
  · exact A.2.elim (fun h => h.2) (fun h => rem _ A.1 h (by rw [(Mer273.aPhase t).1]; decide))
  · exact rem _ B.1 B.2 (by
      rw [show J (high t)%81=42 from (Power263.indexAP (high t)).2.1]
      decide)
end Mer297
