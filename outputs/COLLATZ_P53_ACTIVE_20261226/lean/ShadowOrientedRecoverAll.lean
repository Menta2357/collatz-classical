import ShadowOrientedRecoverLast
namespace ShadowOrientedRecoverAll
open ShadowOrientedHeightVariableEdge ShadowOrientedRecoverLast ShadowOrientedHeightPeriod
open ShadowOrientedLexMinimum ShadowOrientedLastRung
set_option maxHeartbeats 1500000

def seedClass (s : Nat) : Nat :=
  match s with
  | 0 => 5 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 8 | _ => 7

theorem pow2mod3 (k : Nat) : 2^k%3=1 ∨ 2^k%3=2 := by
  induction k with
  | zero => exact Or.inl (by decide)
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with A|A <;> rw [A] <;> decide

theorem units {q c : Nat} (nc : c%3≠0) :
    let z := (2^(q+1)*c)%9
    z=1∨z=2∨z=4∨z=5∨z=7∨z=8 := by
  let z := (2^(q+1)*c)%9
  have H := Nat.mod_mod_of_dvd (2^(q+1)*c) (by decide : 3∣9)
  change z%3=(2^(q+1)*c)%3 at H
  rw [Nat.mul_mod] at H
  have Z : z%3≠0 := by
    have cp : c%3=1∨c%3=2 := by omega
    rcases pow2mod3 (q+1) with p|p <;> rcases cp with t|t <;> rw [p,t] at H <;> omega
  have zl : z<9 := Nat.mod_lt _ (by decide)
  omega

theorem shiftedResidue (q c k : Nat) :
    (2^(q+1+k)*c)%9=((2^k%9)*((2^(q+1)*c)%9))%9 := by
  rw [Nat.pow_add 2 (q+1) k,Nat.mul_comm (2^(q+1)) (2^k),Nat.mul_assoc,Nat.mul_mod]

theorem table {q c s : Nat} (hs : s<6) :
    (2^(q+6-s)*c)%9=7 ↔ (2^(q+1)*c)%9=seedClass s := by
  have zlt := Nat.mod_lt (2^(q+1)*c) (by decide : 0<9)
  have hc : s=0∨s=1∨s=2∨s=3∨s=4∨s=5 := by omega
  rcases hc with h|h|h|h|h|h <;> subst s
  · rw [show q+6-0=q+1+5 by omega,shiftedResidue,show (2:Nat)^5%9=5 by decide]
    change (5*((2^(q+1)*c)%9))%9=7 ↔ (2^(q+1)*c)%9=5
    omega
  · rw [show q+6-1=q+1+4 by omega,shiftedResidue,show (2:Nat)^4%9=7 by decide]
    change (7*((2^(q+1)*c)%9))%9=7 ↔ (2^(q+1)*c)%9=1
    omega
  · rw [show q+6-2=q+1+3 by omega,shiftedResidue,show (2:Nat)^3%9=8 by decide]
    change (8*((2^(q+1)*c)%9))%9=7 ↔ (2^(q+1)*c)%9=2
    omega
  · rw [show q+6-3=q+1+2 by omega,shiftedResidue,show (2:Nat)^2%9=4 by decide]
    change (4*((2^(q+1)*c)%9))%9=7 ↔ (2^(q+1)*c)%9=4
    omega
  · rw [show q+6-4=q+1+1 by omega,shiftedResidue,show (2:Nat)^1%9=2 by decide]
    change (2*((2^(q+1)*c)%9))%9=7 ↔ (2^(q+1)*c)%9=8
    omega
  · rw [show q+6-5=q+1+0 by omega,shiftedResidue,show (2:Nat)^0%9=1 by decide,Nat.one_mul,Nat.mod_mod]
    rfl

theorem seedInjective {s t : Nat} (hs : s<6) (ht : t<6)
    (E : seedClass s=seedClass t) : s=t := by
  have Hs : s=0∨s=1∨s=2∨s=3∨s=4∨s=5 := by omega
  have Ht : t=0∨t=1∨t=2∨t=3∨t=4∨t=5 := by omega
  rcases Hs with h|h|h|h|h|h <;> rcases Ht with k|k|k|k|k|k <;>
    subst s <;> subst t <;> simp [seedClass] at E ⊢

theorem existsGuard {q c : Nat} (nc : c%3≠0) :
    ∃ s, s<6 ∧ (2^(q+6-s)*c)%9=7 := by
  have U := units (q:=q) nc
  dsimp only at U
  rcases U with h|h|h|h|h|h
  · exact ⟨1,by decide,(table (s:=1) (by decide)).mpr h⟩
  · exact ⟨2,by decide,(table (s:=2) (by decide)).mpr h⟩
  · exact ⟨3,by decide,(table (s:=3) (by decide)).mpr h⟩
  · exact ⟨0,by decide,(table (s:=0) (by decide)).mpr h⟩
  · exact ⟨5,by decide,(table (s:=5) (by decide)).mpr h⟩
  · exact ⟨4,by decide,(table (s:=4) (by decide)).mpr h⟩

theorem uniqueGuard {q c s t : Nat} (hs : s<6) (ht : t<6)
    (G : (2^(q+6-s)*c)%9=7) (H : (2^(q+6-t)*c)%9=7) : s=t :=
  seedInjective hs ht (((table hs).mp G).symm.trans ((table ht).mp H))

/-- Every actual high child with exact sufficiently high ternary valuation
    has a uniquely determined recovered mode; if it were the refined
    minimum, that mode could only select one of the first two rungs. -/
theorem fourModes (m q c d : Nat) (qh : 19≤q) (nc : c%3≠0)
    (co : c%2=1) (D : Core m d) (eq : 4*idx m d+3=3^q*c)
    (r : Bool) (LM : LexMinimum (idx m d) r) :
    ∃ n s, s<4 ∧ n+20=q+6-s ∧ Core n c ∧ Holds (edge n m s) c d := by
  obtain ⟨s,hs,G⟩ := existsGuard (q:=q) nc
  obtain ⟨n,E,C,H⟩ := reconstruct (s:=s) (by omega) D co eq G
  have S : s<4 := by
    apply Classical.byContradiction
    intro N
    exact excludeLast (by omega) C D.1 H r LM
  exact ⟨n,s,S,E,C,H⟩
end ShadowOrientedRecoverAll
