import CollatzResidualBase06317

namespace CollatzResidualBase0Rango1418

open CollatzCharacterBridge.CoberturaInverted Base0Regional574 VecinosResiduals
open Base0Reserve14Alternative2 (b q)
open Base0Reserve14Gap7 (t)
open Base0Orders10To12 (LocalIH)
open VecinosRank (firstAux secondAux)

def Guard (s : Nat) : Prop := s%16384=1290 ∧ s%524288≠328970

private theorem factor (s : Nat) (h : Guard s) :
    ∃ k d, k≤4 ∧ d%2=1 ∧ b s+2=16384*(2^k*d) := by
  obtain ⟨low,high⟩ := h
  have div : (b s+2)%16384=0 := by unfold b; omega
  have live : (b s+2)%524288≠0 := by
    intro hm
    have aux := congrArg (fun x : Nat => (316323*x+328970)%524288) hm
    change (316323*((b s+2)%524288)+328970)%524288=328970 at aux
    have cancel : (316323*((b s+2)%524288)+328970)%524288=s%524288 := by
      calc
        _ = (316323*(b s+2)+328970)%524288 := by
          rw [Nat.add_mod (316323*((b s+2)%524288)) 328970 524288,
            Nat.add_mod (316323*(b s+2)) 328970 524288,
            Nat.mul_mod 316323 ((b s+2)%524288) 524288,
            Nat.mul_mod 316323 (b s+2) 524288, Nat.mod_mod]
        _ = s%524288 := by
          unfold b
          rw [show 316323*(550307960976+4052555153018976267*s+2)+328970=
              s+524288*(2445061499916880855*s+332021837503) by omega]
          exact Nat.add_mul_mod_self_left _ _ _
    exact high (cancel.symm.trans aux)
  let z := (b s+2)/16384
  have eq : b s+2=16384*z := by unfold z; omega
  have nz : z%32≠0 := by intro hz; apply live; omega
  by_cases h1 : z%2=1
  · exact ⟨0,z,by decide,h1,by simpa using eq⟩
  by_cases h2 : z%4=2
  · exact ⟨1,z/2,by decide,by omega,by omega⟩
  by_cases h3 : z%8=4
  · exact ⟨2,z/4,by decide,by omega,by omega⟩
  by_cases h4 : z%16=8
  · exact ⟨3,z/8,by decide,by omega,by omega⟩
  · exact ⟨4,z/16,by decide,by omega,by omega⟩

private theorem budget (s : Nat) : 40*(b s+2)<w (t (q s)) := by
  unfold b w t q
  omega

private theorem auxiliaryPrices (s k d : Nat) (hk : k≤4)
    (eq : b s+2=16384*(2^k*d)) :
    firstAux k d<w (t (q s)) ∧ secondAux k d<w (t (q s)) := by
  have bound := budget s
  have cases' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl <;>
    unfold firstAux secondAux <;>
    simp only [Nat.reducePow,Nat.reduceMul] at eq ⊢ <;> omega

theorem transfer (s : Nat) (h : Guard s) (ih : LocalIH (t (q s))) :
    Transfer (w (t (q s))) := by
  obtain ⟨k,d,hk,od,eq⟩ := factor s h
  have dp : 0<d := by omega
  obtain ⟨a,b',ao,bo,ha,hb⟩ := VecinosRank.auxiliaryRanks k d od
  obtain ⟨ae,be⟩ := VecinosResiduals.auxiliariesEligible0 k d dp
  obtain ⟨ap,bp⟩ := auxiliaryPrices s k d hk eq
  have pa := ih _ ap ⟨2,a,by decide,ao,ha⟩ ae
  have pb := ih _ bp ⟨3+k,b',by omega,bo,hb⟩ be
  apply Base0Reserve14Alternative2.transfer_of_b s ih
  rw [show b s=VecinosRank.index k d by unfold VecinosRank.index; omega]
  exact VecinosRank.transferOfAuxiliaries k d dp pa pb

def CoveredRank (i : Nat) : Prop := ∃ s, i=w (t (q s)) ∧ Guard s

theorem disjoint {i : Nat} (h : CoveredRank i) :
    ¬ CollatzResidualBase0Gap7.Gap7 i ∧
    ¬ CollatzResidualBase0Alternative2.Alternative2 i ∧
    ¬ CollatzResidualBase06317.Covered6317 i := by
  obtain ⟨s,rfl,low,_⟩ := h
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,eq,live⟩
    have same : x=q s := by unfold w t at eq; omega
    subst x
    exact Base0Reserve14Alternative2.outside s live
  · rintro ⟨u,eq⟩
    have same : q s=2+2^27*u := by unfold w t at eq; omega
    unfold q at same
    omega
  · rintro ⟨r,eq⟩
    have same : q s=CollatzResidualBase06317.j r := by unfold w t at eq; omega
    unfold CollatzResidualBase06317.j CollatzResidualBase06317.s q at same
    omega

def Covered0 (i : Nat) : Prop := CollatzResidualBase06317.Covered0 i ∨ CoveredRank i

def Remaining0 : Prop := ∀ i, LowRank i → Eligible0 i → ¬ Covered0 i → Transfer i

private theorem parameter (u : Nat) : q (8*u)=2+2^27*u := by
  unfold q
  omega

private theorem previous {i : Nat} (covered : CollatzResidualBase0Reserve13.Covered0 i)
    (ih : ∀ k, k<i → LowRank k → Eligible0 k → Transfer k) : Transfer i := by
  rcases covered with early | ⟨t, h, p, d, e, rfl, hr, pr, guard⟩
  · rcases early with rupture | ⟨j, rfl⟩
    · rcases rupture with reserve | ⟨f, a, t, d, rfl, phase, entry, odd, pivot⟩
      · rcases reserve with oldest | ⟨j, rfl⟩
        · obtain ⟨t, h, d, rfl, phase, lo, hi, entry, odd, guard⟩ := oldest
          rcases guard with admitted | exception
          · exact Base0Orders10To12.edge t h d phase lo hi entry odd admitted ih
          · exact Base0TwoExceptions.edge t h d phase lo hi entry odd ih exception
        · exact Base0Reserve67.transfer j ih
      · exact Base0FirstRupture.edge f a t d phase entry odd pivot ih
    · exact Base0Shadow32.transfer j (fun k hk rk ek => ih k hk rk ek)
  · exact Base0Reserve13Complete.selector hr pr guard ih


theorem restore (remaining : Remaining0) : LowResidual0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro rank eligible
    by_cases covered : Covered0 i
    · rcases covered with (((old | ⟨j,rfl,h⟩) | ⟨u,rfl⟩) | ⟨r,rfl⟩) | ⟨s,rfl,h⟩
      · exact previous old ih
      · exact Base0Reserve14Gap7.transfer_of_resolves j ih h
      · rw [← parameter u] at ih ⊢
        exact Base0Reserve14Alternative2.transfer_two u ih
      · exact CollatzResidualBase06317.transfer r ih
      · exact transfer s h ih
    · exact remaining i rank eligible covered

theorem remaining_iff : CollatzResidualBase06317.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rank eligible outside
    exact old i rank eligible (fun c => outside (Or.inl c))
  · intro rest i rank eligible _
    exact restore rest i rank eligible

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase06317.convergence_iff_remaining.trans (and_congr remaining_iff Iff.rfl)

end CollatzResidualBase0Rango1418
