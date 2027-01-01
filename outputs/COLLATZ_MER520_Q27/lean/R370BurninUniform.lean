import R370BurninMoments
import R370UniformDensity

namespace R370BurninUniform
open R370Multi R370PotentialDrift R370PhysicalMajorant R370GeneralFrame R370GeneralState
open R370BurninMoments R370UniformDensity R370IntervalDensity R370PolynomialHorizon
open R370PhysicalPrefix (Payload Valid)

theorem bound_nonneg (t : Nat) (p : Payload) (hp : Valid p) (D k : Nat) :
    0≤bound t p D k := by
  unfold bound
  have hh : ((99:ℚ)/100)^t≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsub : 0≤1-((99:ℚ)/100)^t := sub_nonneg.mpr hh
  have hQ := hp.2.1
  have hc := cost_nonneg
  positivity

theorem frame_block_burnin (F : Frame) (ok : F.valid) (p : Payload) (eq : p.q=F.s)
    (hp : Valid p) (t n D k v : Nat) (hD : 0<D) (hk : 0<k) (hn : budget D k≤n) :
    ((List.range (2^(t+n))).map (frameFail F (t+n) v)).sum≤bound t p D k*(2:ℚ)^(t+n) := by
  apply (general_block_sum_le F ok (t+n) v).trans
  have h := burnin_rate t n p hp D k hD hk hn
  unfold failRate at h
  have h' := (div_le_iff₀ (by positivity : 0<(2:ℚ)^(t+n))).mp h
  rwa [eq] at h'

theorem frame_uniform_burnin (F : Frame) (ok : F.valid) (p : Payload) (eq : p.q=F.s)
    (hp : Valid p) (t n D k : Nat) (hD : 0<D) (hk : 0<k) (hn : budget D k≤n)
    (a m : Nat) :
    seg (defect F (t+n)) a m≤bound t p D k*m+(bound t p D k+1)*(2:ℚ)^(t+n) := by
  have hb : ∀ v,seg (defect F (t+n)) (2^(t+n)*v) (2^(t+n))≤bound t p D k*(2^(t+n):Nat) := by
    intro v
    rw [defect_block]
    push_cast
    exact frame_block_burnin F ok p eq hp t n D k v hD hk hn
  have h := arbitrary_interval_bound (defect F (t+n)) (2^(t+n)) (by positivity)
    (bound t p D k) (bound_nonneg t p hp D k) hb
    (by intro i; unfold defect; split <;> norm_num)
    (by intro i; unfold defect; split <;> norm_num) a m
  exact_mod_cast h

def shiftPayload (h : Nat) : Payload := ⟨(shiftFrame h).s,(h:ℚ)+1⟩

theorem shiftPayload_valid (h : Nat) : Valid (shiftPayload h) := by
  refine ⟨(shift_valid h).2.2.2,?_,?_⟩
  · unfold shiftPayload; positivity
  · unfold shiftPayload
    change potentialSq (shiftFrame h).s ≤ ((h:ℚ)+1)^2
    have hh : potentialSq (shiftFrame h).s=(h:ℚ) := by
      unfold potentialSq weight separation shiftFrame
      simp
    rw [hh]
    have hn : (0:ℚ)≤h := by positivity
    nlinarith only [hn,sq_nonneg (h:ℚ)]

theorem shift_invariant_burnin (P : Nat → Prop) (inv : ∀ x n, P (iter x n) ↔ P x)
    (h t n D k : Nat) (hD : 0<D) (hk : 0<k) (hn : budget D k≤n) (a m : Nat) :
    seg (mismatch P (shiftFrame h)) a m≤
      bound t (shiftPayload h) D k*m+(bound t (shiftPayload h) D k+1)*(2:ℚ)^(t+n) :=
  (seg_le _ _ a m (mismatch_le P inv (shiftFrame h) (t+n))).trans
    (frame_uniform_burnin (shiftFrame h) (shift_valid h) (shiftPayload h) rfl
      (shiftPayload_valid h) t n D k hD hk hn a m)
end R370BurninUniform
