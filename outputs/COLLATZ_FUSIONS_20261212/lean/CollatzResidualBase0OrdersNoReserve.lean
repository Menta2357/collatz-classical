import CollatzResidualBase0WholeQ

namespace CollatzResidualBase0OrdersNoReserve

open CollatzCharacterBridge.CoberturaInverted Base0Regional574 VecinosResiduals
open Base0Orders10To12 (labels pivotIndex)
open Base0Variable620 (py)
open CollatzResidualBase0WholeQ (Outside rank_route)

def Historical (i : Nat) : Prop :=
  ∃ t h d, i=w t ∧ t%1024=620 ∧ 10≤h ∧ h≤12 ∧
    B t+1=2^h*d ∧ d%2=1 ∧ ¬8192 ∣ pivotIndex h d+1

def Covered0 (i : Nat) : Prop := CollatzResidualBase0WholeQ.Covered0 i ∨ Historical i

def Remaining0 : Prop := ∀ i, LowRank i → Eligible0 i → ¬ Covered0 i → Transfer i

theorem support {i : Nat} (h : Covered0 i) : i%73728=63484 := by
  rcases h with old | ⟨t,h,d,rfl,_⟩
  · exact CollatzResidualBase0WholeQ.support old
  · unfold w
    omega

theorem outside (rest : Remaining0) : Outside := by
  intro i rank eligible out
  exact rest i rank eligible (fun c => out (support c))

private theorem dyadic (n : Nat) (pos : 0<n) :
    ∃ j d : Nat, d%2=1 ∧ n=2^j*d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases od : n%2=1
    · exact ⟨0,n,od,by simp⟩
    obtain ⟨j,z,hz,e⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨j+1,z,hz,?_⟩
    calc
      n = 2*(n/2) := by omega
      _ = 2*(2^j*z) := by rw [e]
      _ = 2^(j+1)*z := by rw [Nat.pow_succ]; ac_rfl


private theorem pivot_transfer (base : Outside) {i : Nat}
    (phase : i%3=0) (reserved : ¬8192 ∣ i+1) : Transfer i := by
  by_cases near : Fusion701Pruned.NeighborGuard i
  · rcases near with ⟨a,k,c,rfl,e,f⟩ | ⟨a,k,c,rfl,e,f⟩
    · exact (Base0Neighbors.base0_even_transfer Fusion701Cobertura.stable a k c e f).mp
    · exact (Base0Neighbors.base0_odd_transfer Fusion701Cobertura.stable a k c e f).mp
  have eligible : Eligible0 i := ⟨by rintro ⟨r,h⟩; omega,reserved,near⟩
  obtain ⟨j,z,odd,eq⟩ := dyadic (i+2) (by omega)
  by_cases small : j<14
  · exact base i ⟨j,z,small,odd,eq⟩ eligible (by omega)
  have parity : i%4=2 := by
    rw [show j=2+(j-2) by omega,Nat.pow_add,show (2:Nat)^2=4 by decide,Nat.mul_assoc] at eq
    omega
  exact rank_route base j i z odd eq eligible parity

theorem transfer (base : Outside) {i : Nat} (historic : Historical i) : Transfer i := by
  obtain ⟨t,h,d,rfl,phase,lo,hi,entry,odd,res⟩ := historic
  obtain ⟨rem,xv,yv,_,_⟩ := labels t h d lo hi entry odd
  have pv : Transfer (pivotIndex h d) := by
    apply pivot_transfer base _ res
    rw [← xv] at rem
    unfold X at rem
    omega
  obtain ⟨_,rank,eligible⟩ := Base0Orders10To12.aBase t h d phase lo hi entry odd
  have pa := base _ rank eligible (by unfold Base0Regional574.a; omega)
  obtain ⟨l,r⟩ := Base0Early620.cut t h d lo entry odd
  rw [← xv] at l
  rw [← yv] at r
  intro hx
  have c := (converges_shift _ (h+15)).mpr hx
  rw [l] at c
  have cv := pv c
  rw [← r] at cv
  have cy := pa ((converges_shift _ (h+2)).mp cv)
  apply (converges_shift _ 13).mp
  rw [(py _).1]
  exact cy

theorem remaining_iff : CollatzResidualBase0WholeQ.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rank eligible free
    exact old i rank eligible (fun c => free (Or.inl c))
  · intro rest i rank eligible free
    by_cases h : Historical i
    · exact transfer (outside rest) h
    · exact rest i rank eligible (fun c => c.elim free h)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0WholeQ.convergence_iff_remaining.trans (and_congr remaining_iff Iff.rfl)

end CollatzResidualBase0OrdersNoReserve
