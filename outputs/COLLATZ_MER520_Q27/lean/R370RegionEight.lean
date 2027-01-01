import R370RegionEightShort
namespace R370RegionEight
open R370GlobalLeastHard R370RegionReverse
open CollatzCharacterBridge.CoberturaInverted
open CollatzCharacterBridge.CoberturaV4Kernel (IH C C_step)
open CollatzCharacterBridge.R370RegionEightShort
open TerrasClock (orbit shortcut shortcut_even shortcut_odd)
set_option maxHeartbeats 1500000

theorem region8 (v : Nat) (sm : ∀ j<v,¬Hard j) :
    ∀ x : Nat, 0<x → 8*(x+1)≤v → Converges x := by
  classical
  have ih : IH v := fun j hj => joinedTransfer j (not_not.mp (sm j hj))
  intro x
  induction x using Nat.strongRecOn with
  | ind x lower =>
    intro pos bound
    have earlier : ∀ y<x,0<y→Converges y := fun y lt yp =>
      lower y lt yp (by omega)
    by_cases one : x=1
    · subst x
      exact ⟨0,rfl⟩
    by_cases even : x%2=0
    · have h := shortcut_even (x:=x) even
      exact (C_step x).mp (earlier _ (by omega) (by omega))
    by_cases phaseOne : x%4=1
    · have h := shortcut_odd (x:=x) (by omega)
      have g := shortcut_even (x:=shortcut x) (by omega)
      exact (C_step x).mp ((C_step _).mp (earlier _ (by omega) (by omega)))
    have phase : x%4=3 := by omega
    have prev : C (x-1) := earlier _ (by omega) (by omega)
    rcases converges_or_very_large_div ih phase bound prev with good | ⟨k,eq⟩
    · exact good
    have kp : 0<k := by omega
    have hx : x=n (k-1) := by unfold n;omega
    subst x
    exact high_reverse _ v sm bound earlier

theorem exclude_by_region8 (i s t : Nat) (small : ∀ j<i,¬Hard j)
    (xp : 0<orbit (X i) s) (yp : 0<orbit (Y i) t)
    (xl : 8*(orbit (X i) s+1)≤i) (yl : 8*(orbit (Y i) t+1)≤i) : ¬Hard i := by
  intro bad
  have a := (converges_shift (X i) s).mp (region8 i small _ xp xl)
  have b := (converges_shift (Y i) t).mp (region8 i small _ yp yl)
  obtain ⟨u,e⟩ := a
  obtain ⟨v,f⟩ := b
  exact bad ⟨u,v,e.trans f.symm⟩
theorem finite42 : ¬Hard 42 := by
  intro bad
  exact bad ⟨4,20,by decide⟩

theorem finite70 : ¬Hard 70 := by
  intro bad
  exact bad ⟨8,19,by decide⟩
end R370RegionEight
