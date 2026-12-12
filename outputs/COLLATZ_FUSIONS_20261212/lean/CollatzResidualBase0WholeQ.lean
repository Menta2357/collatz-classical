import CollatzResidualBase0Rango1418
namespace CollatzResidualBase0WholeQ
open CollatzCharacterBridge.CoberturaInverted Base0Regional574 VecinosResiduals
open Base0Reserve14Alternative2 (b q)
open Base0Reserve14Gap7 (t d v producer)
open Base0Orders10To12 (labels)
open Base0Variable620 (py)

def WholeQ (i : Nat) : Prop := ∃ s, i = w (t (q s))
def Covered0 (i : Nat) : Prop := CollatzResidualBase0Rango1418.Covered0 i ∨ WholeQ i
def Remaining0 : Prop := ∀ i, LowRank i → Eligible0 i → ¬ Covered0 i → Transfer i

/-- Auxiliary obligations outside the entire family of historical origins. -/
def Outside : Prop :=
  ∀ i, LowRank i → Eligible0 i → i%73728 ≠ 63484 → Transfer i

theorem support {i : Nat} (h : Covered0 i) : i%73728=63484 := by
  have hw (u : Nat) : w u%73728=63484 := by unfold w; omega
  rcases h with (((((prior | ⟨j,rfl,_⟩) | ⟨u,rfl⟩) | ⟨r,rfl⟩) | ⟨s,rfl,_⟩) | ⟨s,rfl⟩)
  · rcases prior with early | ⟨u, h, p, d, e, rfl, _⟩
    · rcases early with rupture | ⟨j, rfl⟩
      · rcases rupture with reserve | ⟨f, a, u, d, rfl, _⟩
        · rcases reserve with ⟨u, h, d, rfl, _⟩ | ⟨j, rfl⟩ <;> exact hw _
        · exact hw _
      · exact hw _
    · exact hw _
  all_goals exact hw _

theorem outside (rest : Remaining0) : Outside := by
  intro i rank eligible out
  exact rest i rank eligible fun c => out (support c)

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

/-- Only the 2 mod 4 sector is used, even on arbitrarily high ranks. -/
theorem rank_route (base : Outside) (j : Nat) :
    ∀ i z, z%2=1 → i+2=2^j*z → Eligible0 i → i%4=2 → Transfer i := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro i z odd eq eligible phase
    by_cases lo : j<14
    · exact base i ⟨j,z,lo,odd,eq⟩ eligible (by omega)
    let k := j-14
    have pos : 0<z := by omega
    obtain ⟨l,r,ol,or',el,er⟩ := VecinosRank.auxiliaryRanks k z odd
    obtain ⟨al,ar⟩ := auxiliariesEligible0 k z pos
    have il := ih 2 (by omega) _ l ol el al (by omega)
    have ir := ih (3+k) (by unfold k; omega) _ r or' er ar (by
      have p : 0<2^k*z := Nat.mul_pos (Nat.pow_pos (by decide)) pos
      unfold VecinosRank.secondAux; omega)
    rw [show j=14+k by unfold k; omega, Nat.pow_add,show (2:Nat)^14=16384 by decide,Nat.mul_assoc] at eq
    rw [show i=VecinosRank.index k z by unfold VecinosRank.index; omega]
    exact VecinosRank.transferOfAuxiliaries k z pos il ir

theorem b_transfer (base : Outside) (s : Nat) (notReserved : ¬8192 ∣ b s + 1) :
    Transfer (b s) := by
  by_cases near : Fusion701Pruned.NeighborGuard (b s)
  · rcases near with ⟨i,k,c,eq,res,ph⟩ | ⟨i,k,c,eq,res,ph⟩
    · rw [eq]
      exact (Base0Neighbors.base0_even_transfer Fusion701Cobertura.stable i k c res ph).mp
    · rw [eq]
      exact (Base0Neighbors.base0_odd_transfer Fusion701Cobertura.stable i k c res ph).mp
  have third : b s%3=0 := by unfold b; omega
  have elig : Eligible0 (b s) := ⟨by rintro ⟨r,h⟩; omega,notReserved,near⟩
  obtain ⟨j,z,odd,eq⟩ := dyadic (b s+2) (by omega)
  by_cases small : j<14
  · exact base _ ⟨j,z,small,odd,eq⟩ elig (by omega)
  have phase : b s%4=2 := by
    rw [show j=2+(j-2) by omega,Nat.pow_add,show (2:Nat)^2=4 by decide,Nat.mul_assoc] at eq
    omega
  exact rank_route base j _ z odd eq elig phase

theorem reserved (s : Nat) (h : 8192 ∣ b s+1) :
    ∃ r, s = CollatzResidualBase06317.s r := by
  have inv : s%8192=6317 := by
    calc
      _ = (5027*(b s+1)+6317)%8192 := by
        have e : 5027*(b s+1)+6317 = s+8192*(337695082988+2486840179959276574*s) := by
          unfold b; omega
        rw [e,Nat.add_mul_mod_self_left]
      _ = 6317 := by
        rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd h]
  exact ⟨s/8192, by unfold CollatzResidualBase06317.s; omega⟩

theorem pivot (base : Outside) (s : Nat) : Transfer (v (q s)) := by
  by_cases h : 8192 ∣ b s + 1
  · obtain ⟨r,rfl⟩ := reserved s h
    obtain ⟨al,ae⟩ := CollatzResidualBase06317.aBase r
    obtain ⟨bl,be⟩ := CollatzResidualBase06317.bBase r
    exact CollatzResidualBase06317.pivot r
      (base _ al ae (by unfold CollatzResidualBase06317.a; omega))
      (base _ bl be (by unfold CollatzResidualBase06317.b; omega))
  obtain ⟨low,elig⟩ := Base0Reserve14Gap7.aBase (q s)
  exact Base0Reserve14Alternative2.pivot s
    (base _ low elig (by unfold Base0Reserve14Gap7.a; omega)) (b_transfer base s h)

/-- The three physical shifts come from the original history, never a new origin. -/
theorem transfer (base : Outside) (s : Nat) : Transfer (w (t (q s))) := by
  let j := q s
  obtain ⟨phase,en,od,_,eq,_⟩ := producer j
  obtain ⟨_,xv,yv,_,_⟩ := labels (t j) 10 (d j) (by decide) (by decide) en od
  obtain ⟨l,rCut⟩ := Base0Early620.cut (t j) 10 (d j) (by decide) en od
  rw [← xv,eq] at l
  rw [← yv,eq] at rCut
  obtain ⟨_,rank,elig⟩ := Base0Orders10To12.aBase (t j) 10 (d j) phase (by decide) (by decide) en od
  have pa := base _ rank elig (by unfold Base0Regional574.a; omega)
  intro hx
  have c := (converges_shift _ 25).mpr hx
  rw [l] at c
  have cv := pivot base s c
  change Converges (Y (v j)) at cv
  rw [← rCut] at cv
  have cy := pa ((converges_shift _ 12).mp cv)
  apply (converges_shift _ 13).mp
  rw [(py _).1]
  exact cy

theorem remaining_iff : CollatzResidualBase0Rango1418.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i rank eligible free
    exact old i rank eligible fun h => free (.inl h)
  · intro rest i rank eligible free
    by_cases hw : WholeQ i
    · obtain ⟨s,rfl⟩ := hw
      exact transfer (outside rest) s
    exact rest i rank eligible (fun c => c.elim free hw)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0Rango1418.convergence_iff_remaining.trans (and_congr remaining_iff Iff.rfl)

end CollatzResidualBase0WholeQ
