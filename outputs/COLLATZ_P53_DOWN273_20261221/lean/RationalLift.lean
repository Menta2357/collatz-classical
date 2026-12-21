import GapSelector
import RationalEntry
namespace RationalLift
open GapSelector (F)
open RationalEntry (tick odds)

private theorem halfShift (a y : Nat) : (a+2*y)/2=a/2+y := by omega

private theorem mulParity (D s : Nat) (hd : D%2=1) : D*s%2=s%2 := by
  rw [Nat.mul_mod,hd,Nat.one_mul,Nat.mod_mod]

private theorem evenPart (D n s k v : Nat) (de : D%2=1) (hn : n%2=0)
    (hs : D*s=n+2^(k+1)*v) : D*F s=tick D n+2^k*v := by
  have he2 : 2^(k+1)*v=2*(2^k*v) := by rw [Nat.pow_succ]; ac_rfl
  have he := congrArg (fun x : Nat => x%2) hs
  change (D*s)%2 = (n+2^(k+1)*v)%2 at he
  rw [mulParity D s de,he2] at he
  have se : s%2=0 := by omega
  unfold F tick
  rw [if_pos se,if_pos hn,← Nat.mul_div_assoc D (Nat.dvd_iff_mod_eq_zero.mpr se),hs,he2,halfShift]

private theorem oddPart (D n s k v : Nat) (de : D%2=1) (hn : n%2=1)
    (hs : D*s=n+2^(k+1)*v) : D*F s=tick D n+2^k*(3*v) := by
  have he2 : 2^(k+1)*v=2*(2^k*v) := by rw [Nat.pow_succ]; ac_rfl
  have he := congrArg (fun x : Nat => x%2) hs
  change (D*s)%2 = (n+2^(k+1)*v)%2 at he
  rw [mulParity D s de,he2] at he
  have se : s%2=1 := by omega
  have ds : 2∣(3*s+1) := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have ex : D*(3*s+1)=(3*n+D)+2*(2^k*(3*v)) := by
    calc
      D*(3*s+1)=3*(D*s)+D := by simp only [Nat.mul_add,Nat.mul_one]; ac_rfl
      _ = _ := by rw [hs,he2]; simp only [Nat.mul_add]; ac_rfl
  unfold F tick
  rw [if_neg (by omega : s%2≠0),if_neg (by omega : n%2≠0),← Nat.mul_div_assoc D ds,ex,halfShift]

theorem lift (D : Nat) (de : D%2=1) (j n s v : Nat) (h : D*s=n+2^j*v) :
    D*GapSelector.run j s = RationalEntry.run D j n + 3^(odds D j n)*v := by
  induction j generalizing n s v with
  | zero => simpa [GapSelector.run,RationalEntry.run,odds] using h
  | succ j ih =>
    by_cases hn : n%2=0
    · have hstep := evenPart D n s j v de hn h
      simpa only [GapSelector.run,RationalEntry.run,odds,hn,Nat.zero_add]
        using ih (tick D n) (F s) v hstep
    · have hn1 : n%2=1 := by omega
      have hstep := oddPart D n s j v de hn1 h
      have q := ih (tick D n) (F s) (3*v) hstep
      simp only [GapSelector.run,RationalEntry.run,odds,hn1]
      rw [q,Nat.add_comm 1,Nat.pow_succ,Nat.mul_assoc]

theorem equalSlopeCut (K : Nat) :
    ∃ j g, 0<g ∧ ∀ s v, 3^K*s=1+2^j*v → GapSelector.run j s=g+v := by
  obtain ⟨j,g,hg,hr,ho⟩ := RationalEntry.entry K 1 (by decide)
  refine ⟨j,g,hg,?_⟩
  intro s v h
  have e := lift (3^K) (RationalEntry.powOdd K) j 1 s v h
  rw [hr,ho,← Nat.mul_add] at e
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) e

#print axioms lift
#print axioms equalSlopeCut
end RationalLift
