import R370GlobalLeastHard
import NexoRegion
namespace R370GlobalRegion
open R370GlobalLeastHard CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)

theorem swapped_select (i k s t : Nat)
    (hx : orbit (X i) s=Y k) (hy : orbit (Y i) t=X k) (h : Hard i) : Hard k := by
  intro hk
  have a : Joined (X i) (Y k) := ⟨s,0,hx⟩
  have b : Joined (X k) (Y i) := ⟨0,t,hy.symm⟩
  exact h (joinedTrans a (joinedTrans (joinedSymm hk) b))

theorem exclude_swap (i k s t : Nat) (lt : k<i)
    (hx : orbit (X i) s=Y k) (hy : orbit (Y i) t=X k)
    (h : ∀ j<i, ¬Hard j) : ¬Hard i := by
  intro bad
  exact h k lt (swapped_select i k s t hx hy bad)

theorem single_swap_excludes_least (m : Nat)
    (h : ∀ j<448+512*m, ¬Hard j) : ¬Hard (448+512*m) := by
  obtain ⟨hx,hy,_,_⟩ := single_swap m
  exact exclude_swap _ (23+27*m) 9 9 (by omega) hx hy h

theorem smaller_region (i n : Nat) (small : ∀ j<i,¬Hard j)
    (pos : 0<n) (bound : 171*(n+1)≤i) : Converges n := by
  classical
  apply CollatzCharacterBridge.NexoRegion.converges_of_le (v:=i) _ n pos bound
  intro j hj
  exact joinedTransfer j (not_not.mp (small j hj))

theorem exclude_by_region (i s t : Nat) (small : ∀ j<i, ¬Hard j)
    (xp : 0<orbit (X i) s) (yp : 0<orbit (Y i) t)
    (xl : 171*(orbit (X i) s+1)≤i) (yl : 171*(orbit (Y i) t+1)≤i) : ¬Hard i := by
  intro bad
  have a := (converges_shift (X i) s).mp (smaller_region i _ small xp xl)
  have b := (converges_shift (Y i) t).mp (smaller_region i _ small yp yl)
  obtain ⟨u,e⟩ := a
  obtain ⟨v,f⟩ := b
  exact bad ⟨u,v,e.trans f.symm⟩
end R370GlobalRegion
