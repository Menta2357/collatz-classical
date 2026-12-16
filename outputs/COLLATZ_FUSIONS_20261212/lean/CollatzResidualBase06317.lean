import CollatzResidualBase0Alternative2

namespace CollatzResidualBase06317
open CollatzCharacterBridge.CoberturaInverted Base0Regional574 VecinosResiduals
open Base0Orders10To12 (LocalIH labels)
open Base0Variable620 (Path liftPath py)
open Base0Reserve14Gap7 (t d v producer)
open Base0Reserve14Alternative2 (q)

def s (r : Nat) := 6317+8192*r
def j (r : Nat) := q (s r)
def a (r : Nat) := 265765288041824938186066+344649238497994142121984*r
def b (r : Nat) := 331831921908036868407292+430325645751496420098048*r

theorem prices (r : Nat) : a r<w (t (j r)) ∧ b r<w (t (j r)) := by
  unfold a b w t j q s
  omega
theorem aBase (r : Nat) : LowRank (a r) ∧ Eligible0 (a r) := by
  have facts : a r%4=2 ∧ (a r+1)%3=2 ∧ (a r+1)%8192=5459 := by unfold a; omega
  refine ⟨⟨2,66441322010456234546517+86162309624498535530496*r,by decide,by omega,by unfold a; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨i,k,c,f,_,_⟩ | ⟨i,k,c,f,_,_⟩) <;> omega
theorem bBase (r : Nat) : LowRank (b r) ∧ Eligible0 (b r) := by
  have facts : b r%4=0 ∧ (b r+1)%3=2 ∧ (b r+1)%8192=8189 := by unfold b; omega
  refine ⟨⟨1,165915960954018434203647+215162822875748210049024*r,by decide,by omega,by unfold b; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨i,k,c,f,res,phase⟩ | ⟨i,k,c,f,_,_⟩)
    · have h : (9*i+1)%128=120 := by unfold b at f; omega
      cases k with
      | zero => simp at res phase; omega
      | succ k =>
        cases k with
        | zero => simp at res phase; omega
        | succ k =>
          have e : 2*4^(k+1+1)*c=32*(4^k*c) := by
            rw [Nat.pow_succ,Nat.pow_succ]
            change 2*(4^k*4*4)*c=(2*4*4)*(4^k*c)
            ac_rfl
          rw [e] at res
          omega
    · omega
theorem Xa (r : Nat) : Path (X (a r)) 4 (149492974523526527729663+193865196655121704943616*r) 1 8 "EEEO" := by
  have base : Path 797295864125474814558200 4 149492974523526527729663 1 8 "EEEO" := by unfold Path; decide +kernel
  rw [show X (a r)=797295864125474814558200+2^4*(64621732218373901647872*r) by unfold X a; omega,
      show 149492974523526527729663+193865196655121704943616*r=149492974523526527729663+3^1*(64621732218373901647872*r) by omega]
  exact liftPath base _
theorem Ya (r : Nat) : Path (Y (a r)) 8 (756808183525353046631417+981442558066553631277056*r) 3 98 "EOEEOOEE" := by
  have base : Path 7175662777129273331023802 8 756808183525353046631417 3 98 "EOEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (a r)=7175662777129273331023802+2^8*(36349724372835319676928*r) by unfold Y a; omega,
      show 756808183525353046631417+981442558066553631277056*r=756808183525353046631417+3^3*(36349724372835319676928*r) by omega]
  exact liftPath base _
theorem Xb (r : Nat) : Path (X (b r)) 21 (756808183525353046631417+981442558066553631277056*r) 13 9225790 "EOOEOOEOOEOOEOOOEEOEO" := by
  have base : Path 995495765724110605221878 21 756808183525353046631417 13 9225790 "EOOEOOEOOEOOEOOOEEOEO" := by unfold Path; decide +kernel
  rw [show X (b r)=995495765724110605221878+2^21*(615585774066204672*r) by unfold X b; omega,
      show 756808183525353046631417+981442558066553631277056*r=756808183525353046631417+3^13*(615585774066204672*r) by omega]
  exact liftPath base _
theorem Yb (r : Nat) : Path (Y (b r)) 17 (1345436770711738749566969+1744786769896095344492544*r) 9 1699336 "EEEOEEEEOOOOOOOEO" := by
  have base : Path 8959461891516995446996904 17 1345436770711738749566969 9 1699336 "EEEOEEEEOOOOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (b r)=8959461891516995446996904+2^17*(88644351465533472768*r) by unfold Y b; omega,
      show 1345436770711738749566969+1744786769896095344492544*r=1345436770711738749566969+3^9*(88644351465533472768*r) by omega]
  exact liftPath base _
theorem pivot (r : Nat) (pa : Transfer (a r)) (pb : Transfer (b r)) : Transfer (v (j r)) := by
  intro hv
  have ha : Converges (TerrasClock.orbit (X (a r)) 4) := by
    rw [(Xa r).1,show 149492974523526527729663+193865196655121704943616*r=X (v (j r)) by unfold X v j q s; omega]
    exact hv
  have hb := (converges_shift _ 8).mpr (pa ((converges_shift _ 4).mp ha))
  rw [(Ya r).1,← (Xb r).1] at hb
  have hy := (converges_shift _ 17).mpr (pb ((converges_shift _ 21).mp hb))
  rw [(Yb r).1,show 1345436770711738749566969+1744786769896095344492544*r=Y (v (j r)) by unfold Y v j q s; omega] at hy
  exact hy

theorem transfer (r : Nat) (ih : LocalIH (t (j r))) : Transfer (w (t (j r))) := by
  let k := j r
  obtain ⟨phase,en,od,_,eq,_⟩ := producer k
  obtain ⟨_,xv,yv,_,_⟩ := labels (t k) 10 (d k) (by decide) (by decide) en od
  obtain ⟨l,rCut⟩ := Base0Early620.cut (t k) 10 (d k) (by decide) en od
  rw [← xv,eq] at l
  rw [← yv,eq] at rCut
  obtain ⟨lt,rank,elig⟩ := Base0Orders10To12.aBase (t k) 10 (d k) phase (by decide) (by decide) en od
  have pv := pivot r (ih _ (prices r).1 (aBase r).1 (aBase r).2)
    (ih _ (prices r).2 (bBase r).1 (bBase r).2)
  intro hx
  have c := (converges_shift _ 25).mpr hx
  rw [l] at c
  have cv := pv c
  rw [← rCut] at cv
  have cy := ih _ lt rank elig ((converges_shift _ 12).mp cv)
  apply (converges_shift _ 13).mp
  rw [(py _).1]; exact cy

def Covered6317 (i : Nat) : Prop := ∃ r, i=w (t (j r))

theorem disjoint {i : Nat} (h : Covered6317 i) :
    ¬ CollatzResidualBase0Gap7.Gap7 i ∧ ¬ CollatzResidualBase0Alternative2.Alternative2 i := by
  obtain ⟨r,rfl⟩ := h
  constructor
  · rintro ⟨x,eq,live⟩
    have same : x=j r := by unfold w t at eq; omega
    subst x
    exact Base0Reserve14Alternative2.outside (s r) live
  · rintro ⟨u,eq⟩
    have same : j r=2+2^27*u := by unfold w t at eq; omega
    unfold j q s at same
    omega

def Covered0 (i : Nat) : Prop := CollatzResidualBase0Alternative2.Covered0 i ∨ Covered6317 i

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
    · rcases covered with ((old | ⟨j,rfl,h⟩) | ⟨u,rfl⟩) | ⟨r,rfl⟩
      · exact previous old ih
      · exact Base0Reserve14Gap7.transfer_of_resolves j ih h
      · rw [← parameter u] at ih ⊢
        exact Base0Reserve14Alternative2.transfer_two u ih
      · exact transfer r ih
    · exact remaining i rank eligible covered

theorem remaining_iff : CollatzResidualBase0Alternative2.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rank eligible outside
    exact old i rank eligible (fun c => outside (Or.inl c))
  · intro rest i rank eligible _
    exact restore rest i rank eligible

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0Alternative2.convergence_iff_remaining.trans (and_congr remaining_iff Iff.rfl)

end CollatzResidualBase06317
