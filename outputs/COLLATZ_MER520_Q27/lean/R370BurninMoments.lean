import R370PolynomialHorizon
namespace R370BurninMoments
open R370Multi R370PotentialDrift R370PhysicalMajorant R370GeneralState
open R370PolynomialHorizon
open R370PhysicalPrefix (Payload Valid)
open R370CycleIteration (maxL prob)
open R370OccupationBridge (totalRat)

theorem height_square_mean (s : State) :
    (((child s 0).d:ℚ)^2+((child s 1).d:ℚ)^2)/2≤(s.d:ℚ)^2+1 := by
  rw [child_height,child_height]
  by_cases hb : s.B%2=0
  · rw [second_even s 0 (by decide) hb,second_even s 1 (by decide) hb]
    have h0 : ¬s.d+0<0 := by omega
    have h1 : ¬s.d+1<1 := by omega
    rw [if_neg h0,if_neg h1,show s.d+0-0=s.d by omega,show s.d+1-1=s.d by omega]
    linarith
  · rw [second_odd s 0 (by decide) hb,second_odd s 1 (by decide) hb]
    by_cases hz : s.d=0
    · simp [hz]
    · have hp : 0<s.d := by omega
      have ha : ¬s.d+0<1 := by omega
      have hb' : ¬s.d+1<0 := by omega
      simp only [Nat.sub_zero,show 1-0=1 by decide,show 1-1=0 by decide,if_neg ha,if_neg hb',Nat.add_zero]
      rw [if_neg (by omega : ¬s.d<1)]
      have hcast : ((s.d-1:Nat):ℚ)=(s.d:ℚ)-1 := Nat.cast_sub (by omega)
      rw [hcast]
      push_cast
      ring_nf
      exact le_rfl

theorem payload_polynomial (p : Payload) (hp : Valid p) (k n : Nat)
    (hk : 0<k) (hn : horizon p.q k≤n) :
    totalRat n (stateFail p.q)≤(2:ℚ)^n*((p.Q+31931+cost)/(k:ℚ)) := by
  have hh := cutoff_ge p.q k hk
  have h := general_word_defect maxL (cutoffM p.q k) (cutoffH p.q k) k n p hp cost
     (Nat.le_refl _) (by omega) (by omega) (by omega) (Nat.le_refl _) hk
     cost_nonneg cost_pays hn
  have ht := timeout_rate p.q k hk
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (p.Q+31920+cost)/(k:ℚ)+11/(k:ℚ)=(p.Q+31931+cost)/(k:ℚ) := by ring
  rw [←he]
  exact add_le_add_left ht _
end R370BurninMoments

namespace R370BurninMoments
open R370Multi R370PotentialDrift R370PhysicalMajorant R370GeneralState
open R370PolynomialHorizon
open R370PhysicalPrefix (Payload Valid adv adv_valid)
open R370CycleIteration (maxL prob total_rat_le)
open R370OccupationBridge (totalRat rat_branches)
open R370FiniteWalk (words word_count)

def failRate (n : Nat) (s : State) : ℚ := totalRat n (stateFail s)/(2:ℚ)^n

theorem rate_succ (n : Nat) (s : State) :
    failRate (n+1) s=(failRate n (child s 0)+failRate n (child s 1))/2 := by
  unfold failRate
  rw [rat_branches,pow_succ]
  change (totalRat n (stateFail (child s 0))+totalRat n (stateFail (child s 1)))/((2:ℚ)^n*2)=_
  ring

theorem rate_le_one (n : Nat) (s : State) : failRate n s≤1 := by
  unfold failRate
  apply (div_le_iff₀ (by positivity : 0<(2:ℚ)^n)).mpr
  rw [one_mul]
  have h := total_rat_le n (stateFail s) (fun _=>1) (fun w hw=>by unfold stateFail; split <;> norm_num)
  have hc : totalRat n (fun _=>1)=(2:ℚ)^n := by
    unfold totalRat
    change ((words n).map (Function.const R370FiniteWalk.Word (1:ℚ))).sum=_
    rw [List.map_const]
    simp [word_count]
  rw [←hc]
  exact h

theorem weight_le_one (s : State) : weight s≤1 := by
  unfold weight
  exact pow_le_one₀ (by norm_num [R370RationalMajorant.r]) (by norm_num [R370RationalMajorant.r])

def budget (D k : Nat) : Nat := (3*(maxL+D+1)^2+maxL+1)*k^5

def continuationBound (p : Payload) (D k : Nat) : ℚ :=
  (p.Q+31931+cost)/(k:ℚ)+(p.q.d:ℚ)^2/(D:ℚ)^2

theorem continuation (p : Payload) (hp : Valid p) (D k n : Nat)
    (hD : 0<D) (hk : 0<k) (hn : budget D k≤n) :
    failRate n p.q≤continuationBound p D k := by
  by_cases hd : p.q.d≤D
  · have hm : maxL+p.q.d+1≤maxL+D+1 := by omega
    have hm2 := Nat.pow_le_pow_left hm 2
    have hbudget : (3*(maxL+p.q.d+1)^2+maxL+1)*k^5≤budget D k := by
      unfold budget
      exact Nat.mul_le_mul_right _ (by omega)
    have h := payload_polynomial p hp k n hk ((polynomial_horizon_bound p.q k hk).trans (hbudget.trans hn))
    have hr : failRate n p.q≤(p.Q+31931+cost)/(k:ℚ) := by
      unfold failRate
      apply (div_le_iff₀ (by positivity : 0<(2:ℚ)^n)).mpr
      calc
        totalRat n (stateFail p.q) ≤ (2:ℚ)^n*((p.Q+31931+cost)/(k:ℚ)) := h
        _ = _ := by ring
    exact hr.trans (le_add_of_nonneg_right (by positivity))
  · have hdq : (D:ℚ)≤(p.q.d:ℚ) := by exact_mod_cast (by omega : D≤p.q.d)
    have hpD : 0<(D:ℚ)^2 := by positivity
    have hratio : 1≤(p.q.d:ℚ)^2/(D:ℚ)^2 := by
      apply (le_div_iff₀ hpD).mpr
      rw [one_mul]
      nlinarith
    have hQ : 0≤(p.Q+31931+cost)/(k:ℚ) :=
      div_nonneg (by linarith [hp.2.1,cost_nonneg]) (by positivity)
    unfold continuationBound
    exact (rate_le_one n p.q).trans (by linarith)

def bound (t : Nat) (p : Payload) (D k : Nat) : ℚ :=
  (((99:ℚ)/100)^t*p.Q+100*(1-((99:ℚ)/100)^t)+31931+cost)/(k:ℚ)
    + ((p.q.d:ℚ)^2+t)/(D:ℚ)^2

theorem burnin_rate (t n : Nat) (p : Payload) (hp : Valid p) (D k : Nat)
    (hD : 0<D) (hk : 0<k) (hn : budget D k≤n) :
    failRate (t+n) p.q≤bound t p D k := by
  induction t generalizing p with
  | zero =>
    simpa [bound,continuationBound] using continuation p hp D k n hD hk hn
  | succ t ih =>
    have h0 := ih (adv p false) (adv_valid p false hp)
    have h1 := ih (adv p true) (adv_valid p true hp)
    have hm := mean_renew p.q p.Q hp.2.1
    have hw := weight_le_one p.q
    have hQ : ((adv p false).Q+(adv p true).Q)/2≤(99:ℚ)/100*p.Q+1 := by
      change (renewQ p.q 0 p.Q+renewQ p.q 1 p.Q)/2≤_
      linarith
    have hd := height_square_mean p.q
    let A : ℚ := ((99:ℚ)/100)^t
    have hA : 0≤A := by positivity
    have hQ' := mul_le_mul_of_nonneg_left hQ hA
    have hqdiv := div_le_div_of_nonneg_right
      (add_le_add_right hQ' (100*(1-A)+31931+cost))
      (show 0≤(k:ℚ) by positivity)
    have hd' := div_le_div_of_nonneg_right
      (add_le_add_right hd (t:ℚ))
      (show 0≤(D:ℚ)^2 by positivity)
    rw [Nat.succ_add,rate_succ]
    calc
      _ ≤ (bound t (adv p false) D k+bound t (adv p true) D k)/2 := by
        change (failRate (t+n) (adv p false).q+failRate (t+n) (adv p true).q)/2≤_
        linarith
      _ = (A*(((adv p false).Q+(adv p true).Q)/2)+(100*(1-A)+31931+cost))/(k:ℚ)
          + ((((child p.q 0).d:ℚ)^2+((child p.q 1).d:ℚ)^2)/2+t)/(D:ℚ)^2 := by
        unfold bound A
        simp only [adv,Bool.toNat_false,Bool.toNat_true]
        ring
      _ ≤ (A*((99:ℚ)/100*p.Q+1)+(100*(1-A)+31931+cost))/(k:ℚ)
          + ((p.q.d:ℚ)^2+1+t)/(D:ℚ)^2 := add_le_add hqdiv hd'
      _ = bound (t+1) p D k := by
        unfold bound A
        rw [pow_succ]
        push_cast
        ring
end R370BurninMoments
