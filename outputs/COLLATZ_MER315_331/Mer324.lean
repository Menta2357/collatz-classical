import Mer323

noncomputable section
namespace Mer324
open Filter TerrasClock
open scoped Topology Classical

def Meet (i : Nat) : Prop :=
  ∃ k : Nat, orbit (3*i+2) k = orbit (27*i+20) k

def Bad (N : Nat) := (Finset.range N).filter (fun i => ¬Meet i)
def Good (N : Nat) := (Finset.range N).filter Meet

theorem mem_bad (i N : Nat) : i ∈ Bad N ↔ i<N ∧
    ∀ k : Nat, orbit (3*i+2) k ≠ orbit (27*i+20) k := by
  simp [Bad,Meet]

theorem mem_good (i N : Nat) : i ∈ Good N ↔ i<N ∧
    ∃ k : Nat, orbit (3*i+2) k = orbit (27*i+20) k := by
  simp [Good,Meet]

theorem partition (N : Nat) : (Good N).card + (Bad N).card = N := by
  unfold Good Bad
  rw [Finset.filter_card_add_filter_neg_card_eq_card, Finset.card_range]

theorem badBound (k N : Nat) :
    (Bad N).card ≤ (3*N/2^k+1)*Mer322.count k (2,2) := by
  refine le_trans (Finset.card_le_card ?_) (Mer323.indexBound k N)
  intro i hi
  obtain ⟨lt,miss⟩ := (mem_bad i N).mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,miss k⟩

theorem scale (k N : Nat) (size : 2^k≤N) :
    (Bad N).card * 2^k ≤ 4*Mer322.count k (2,2)*N := by
  have bound : (3*N/2^k+1)*2^k ≤ 4*N := by
    rw [Nat.add_mul,one_mul]
    have h := Nat.div_mul_le_self (3*N) (2^k)
    omega
  calc
    _ ≤ (3*N/2^k+1)*Mer322.count k (2,2)*2^k :=
      Nat.mul_le_mul_right _ (badBound k N)
    _ = ((3*N/2^k+1)*2^k)*Mer322.count k (2,2) := by ring
    _ ≤ (4*N)*Mer322.count k (2,2) := Nat.mul_le_mul_right _ bound
    _ = _ := by ring

theorem ratioBound (k N : Nat) (size : 2^k≤N) :
    ((Bad N).card:ℝ)/N ≤ 4*Mer322.S k (2,2) := by
  have n : 0<N := lt_of_lt_of_le (by positivity) size
  unfold Mer322.S
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast scale k N size

theorem badDensity :
    Tendsto (fun N : Nat => ((Bad N).card:ℝ)/N) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨k,h⟩ := Metric.tendsto_atTop.mp (Mer322.tendsto_zero (2,2))
    (ε/4) (by positivity)
  have small := h k le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Mer322.bounds k (2,2)).1] at small
  refine ⟨2^k,?_⟩
  intro N size
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt (ratioBound k N size) (by linarith)

theorem complement (N : Nat) (pos : 0<N) :
    ((Good N).card:ℝ)/N = 1-((Bad N).card:ℝ)/N := by
  have e : ((Good N).card:ℝ)+(Bad N).card=N := by exact_mod_cast partition N
  apply eq_sub_of_add_eq
  rw [←add_div,e,div_self (by positivity)]

theorem goodDensity :
    Tendsto (fun N : Nat => ((Good N).card:ℝ)/N) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub badDensity
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:Nat)] with N pos
  exact (complement N pos).symm

end Mer324
