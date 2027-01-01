import Mer324

noncomputable section
namespace Mer325
open Mer315 Mer323 Filter TerrasClock
open scoped Topology Classical

def window (x y : Nat → Nat) (k a N : Nat) :=
  misses k N (fun t => x (a+t)) (fun t => y (a+t))

theorem shift (H p a : Nat) :
    (fun t => val H p (a+t)) = val (val H p a) p := by
  funext t
  unfold val
  ring

theorem finiteBound (H M L p k a N : Nat) :
    (window (val H (p+L)) (val M p) k a N).card ≤
      (N/2^k+1)*Mer322.count k (L,gap H M L) := by
  have large : N ≤ 2^k*(N/2^k+1) := by
    have r := Nat.mod_lt N (show 0<2^k by positivity)
    have e := Nat.mod_add_div N (2^k)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h := physicalBound k (N/2^k+1) (val H (p+L) a) (val M p a) L p
  rw [constantGap] at h
  unfold window
  rw [shift,shift]
  refine le_trans (Finset.card_le_card ?_) h
  intro t ht
  obtain ⟨r,d⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp r).trans_le large),d⟩

theorem ratio (H M L p k a N : Nat) (size : 2^k≤N) :
    ((window (val H (p+L)) (val M p) k a N).card:ℝ)/N ≤
      2*Mer322.S k (L,gap H M L) := by
  have bound : (N/2^k+1)*2^k ≤ 2*N := by
    rw [Nat.add_mul,one_mul]
    have h := Nat.div_mul_le_self N (2^k)
    omega
  have scale : (window (val H (p+L)) (val M p) k a N).card * 2^k ≤
      2*Mer322.count k (L,gap H M L)*N := by
    calc
      _ ≤ (N/2^k+1)*Mer322.count k (L,gap H M L)*2^k :=
        Nat.mul_le_mul_right _ (finiteBound H M L p k a N)
      _ = ((N/2^k+1)*2^k)*Mer322.count k (L,gap H M L) := by ring
      _ ≤ (2*N)*Mer322.count k (L,gap H M L) := Nat.mul_le_mul_right _ bound
      _ = _ := by ring
  have n : 0<N := lt_of_lt_of_le (by positivity) size
  unfold Mer322.S
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast scale

def Uniform (x y : Nat → Nat) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ k : Nat, ∀ a N : Nat, 2^k≤N →
    ((window x y k a N).card:ℝ) ≤ ε*N

theorem uniform (H M L p : Nat) : Uniform (val H (p+L)) (val M p) := by
  intro ε pos
  obtain ⟨k,h⟩ := Metric.tendsto_atTop.mp (Mer322.tendsto_zero (L,gap H M L))
    (ε/2) (by positivity)
  have small := h k le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Mer322.bounds k (L,gap H M L)).1] at small
  refine ⟨k,?_⟩
  intro a N size
  have n : 0<N := lt_of_lt_of_le (by positivity) size
  apply (div_le_iff₀ (by positivity : 0<(N:ℝ))).mp
  exact le_trans (ratio H M L p k a N size) (by linarith)

theorem neighbors (j : Nat) : Uniform (fun n => n+j) id := by
  have h := uniform j 0 0 0
  have A : val j (0+0) = fun n => n+j := by funext n; unfold val; ring
  have B : val 0 0 = id := by funext n; simp [val]
  rwa [A,B] at h

theorem original : Uniform (fun i => 27*i+20) (fun i => 3*i+2) := by
  have h := uniform 20 2 2 1
  have A : val 20 (1+2) = fun i => 27*i+20 := by funext i; unfold val; ring
  have B : val 2 1 = fun i => 3*i+2 := by funext i; unfold val; ring
  rwa [A,B] at h

def bad (x y : Nat → Nat) (a N : Nat) : Finset Nat :=
  (Finset.range N).filter (fun t => ¬∃ k : Nat, orbit (x (a+t)) k = orbit (y (a+t)) k)

theorem mem_bad (x y : Nat → Nat) (a N t : Nat) :
    t ∈ bad x y a N ↔ t<N ∧ ∀ k, orbit (x (a+t)) k ≠ orbit (y (a+t)) k := by
  simp [bad]

theorem bad_le (x y : Nat → Nat) (a N k : Nat) :
    (bad x y a N).card ≤ (window x y k a N).card := by
  apply Finset.card_le_card
  intro t ht
  obtain ⟨l,h⟩ := (mem_bad x y a N t).mp ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,h k⟩

def worst (x y : Nat → Nat) (N : Nat) : ℝ :=
  ⨆ a : Nat, ((bad x y a N).card:ℝ)/N

theorem banachZero {x y : Nat → Nat} (h : Uniform x y) :
    Tendsto (worst x y) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨k,all⟩ := h (ε/2) (by positivity)
  refine ⟨2^k,?_⟩
  intro N size
  have n : 0<N := lt_of_lt_of_le (by positivity) size
  have upper (a : Nat) : ((bad x y a N).card:ℝ)/N ≤ ε/2 := by
    apply (div_le_iff₀ (by positivity : 0<(N:ℝ))).mpr
    exact le_trans (by exact_mod_cast bad_le x y a N k) (all a N size)
  have low : 0 ≤ worst x y N := by
    have bdd : BddAbove (Set.range (fun a => ((bad x y a N).card:ℝ)/N)) := by
      refine ⟨ε/2,?_⟩
      rintro _ ⟨a,rfl⟩
      exact upper a
    exact le_trans (by positivity) (le_ciSup bdd 0)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg low]
  exact lt_of_le_of_lt (ciSup_le upper) (by linarith)

theorem affineBanach (H M L p : Nat) :
    Tendsto (worst (val H (p+L)) (val M p)) atTop (𝓝 0) :=
  banachZero (uniform H M L p)

theorem neighborsBanach (j : Nat) :
    Tendsto (worst (fun n => n+j) id) atTop (𝓝 0) :=
  banachZero (neighbors j)

theorem originalBanach :
    Tendsto (worst (fun i => 27*i+20) (fun i => 3*i+2)) atTop (𝓝 0) :=
  banachZero original

end Mer325
