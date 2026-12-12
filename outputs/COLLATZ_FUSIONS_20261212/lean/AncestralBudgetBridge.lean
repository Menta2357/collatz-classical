import GeneralMacroOrder
import ForcedTernaryHeight

/-! A deterministic interface for an ancestral selection argument.
The ancestor x need not lie on the forward orbit of the comparison origin N.
Neither density nor occurrence is assumed: all meetings are physical inputs.
Every source comparison remains against N, not against x. -/
set_option Elab.async false
namespace CollatzBandExit

/-- Two meetings on the ancestor's actual trajectory give a meeting of the
original N and z. The two resulting clocks are retained explicitly. -/
theorem ancestral_encounters_compose {N x z p r s t : ℕ}
    (hxa : orbit x r=orbit N p) (hxz : orbit x s=orbit z t) :
    orbit N (p+s)=orbit z (t+r) := by
  calc
    _ = orbit (orbit N p) s := orbit_shift N p s
    _ = orbit (orbit x r) s := by rw [hxa]
    _ = orbit x (r+s) := (orbit_shift x r s).symm
    _ = orbit x (s+r) := by rw [Nat.add_comm r s]
    _ = orbit (orbit x s) r := orbit_shift x s r
    _ = _ := by rw [hxz,orbit_shift]

/-- The source must be below the original threshold N. The ancestor's own
height x is never used as a substitute comparison level. -/
theorem ancestral_encounters_original_exit {N x z p r s t : ℕ}
    (hxa : orbit x r=orbit N p) (hxz : orbit x s=orbit z t)
    (hzpos : 0<z) (hzodd : z%2=1) (hzN : z<N) : smallerSourceExit N := by
  exact ⟨z,p+s,t+r,hzpos,hzodd,hzN,ancestral_encounters_compose hxa hxz⟩

/-- Induction remains explicit and is over the original seed, even when the
physical certificate was found by inspecting another ancestor. -/
theorem ancestral_encounters_founded {N x z p r s t : ℕ}
    (hxa : orbit x r=orbit N p) (hxz : orbit x s=orbit z t)
    (hzpos : 0<z) (hzodd : z%2=1) (hzN : z<N)
    (hsmaller : ∀ a<N,0<a → a%2=1 → reachesOne a) : reachesOne N :=
  reaches_one_of_smaller_source_exit hsmaller
    (ancestral_encounters_original_exit hxa hxz hzpos hzodd hzN)

/-- Every actual ancestor of a hypothetical minimal exception inherits the
same prohibition of sources below N. This asserts no ancestor selection. -/
theorem minimal_failure_ancestral_source_bound {N x z p r s t : ℕ}
    (hsmaller : ∀ a<N,0<a → a%2=1 → reachesOne a)
    (hfail : ¬reachesOne N)
    (hxa : orbit x r=orbit N p) (hxz : orbit x s=orbit z t)
    (hzpos : 0<z) (hzodd : z%2=1) : N≤z := by
  by_contra h
  exact hfail (ancestral_encounters_founded hxa hxz hzpos hzodd (by omega) hsmaller)

/-- The two histories at a common checkpoint are proportional, not equal.
Their additive costs are never combined or reset. -/
theorem ancestral_shared_tail_two_ledgers {N x p r : ℕ}
    (hxa : orbit x r=orbit N p) :
    ratio N p*((x:ℚ)+additiveCost x r)=
      ratio x r*((N:ℚ)+additiveCost N p) := by
  have hx := weighted_identity x r
  have hN := weighted_identity N p
  change ratio x r*(orbit x r:ℚ)=(x:ℚ)+additiveCost x r at hx
  change ratio N p*(orbit N p:ℚ)=(N:ℚ)+additiveCost N p at hN
  rw [←hx,←hN,hxa]
  ring

/-- Changing the ancestor at the SAME shared checkpoint does not change a
fixed state-based guard against N. The positive ratios cancel separately. -/
theorem ancestral_shared_tail_guard_iff {N x p r : ℕ}
    (hxa : orbit x r=orbit N p) (A B : ℚ) :
    (A*((x:ℚ)+additiveCost x r+ratio x r)<B*ratio x r*((N:ℚ)+1)) ↔
    (A*((N:ℚ)+additiveCost N p+ratio N p)<B*ratio N p*((N:ℚ)+1)) := by
  have hx := weighted_identity x r
  have hN := weighted_identity N p
  change ratio x r*(orbit x r:ℚ)=(x:ℚ)+additiveCost x r at hx
  change ratio N p*(orbit N p:ℚ)=(N:ℚ)+additiveCost N p at hN
  have ex : A*((x:ℚ)+additiveCost x r+ratio x r)=
      ratio x r*(A*((orbit N p:ℚ)+1)) := by rw [←hx,hxa];ring
  have eN : A*((N:ℚ)+additiveCost N p+ratio N p)=
      ratio N p*(A*((orbit N p:ℚ)+1)) := by rw [←hN];ring
  have bx : B*ratio x r*((N:ℚ)+1)=ratio x r*(B*((N:ℚ)+1)) := by ring
  have bN : B*ratio N p*((N:ℚ)+1)=ratio N p*(B*((N:ℚ)+1)) := by ring
  rw [ex,eN,bx,bN,mul_lt_mul_left (ratio_pos x r),mul_lt_mul_left (ratio_pos N p)]

/-- A source built from an ancestor's checkpoint is compared to the external
original N. Its own ledger is x,C_x,g_x, not the ledger N,C_N,g_N. -/
theorem ancestral_ternary_external_guard {N x k Y σ z : ℕ}
    (hy : orbit x k=Y)
    (hnet : 3^σ*(z+1)=2^(σ-1)*(Y+1)) :
    z<N ↔ (2:ℚ)^(σ-1)*((x:ℚ)+additiveCost x k+ratio x k)<
      (3:ℚ)^σ*ratio x k*((N:ℚ)+1) := by
  have hq : (3:ℚ)^σ*((z:ℚ)+1)=(2:ℚ)^(σ-1)*((Y:ℚ)+1) := by
    exact_mod_cast hnet
  have hx := weighted_identity x k
  change ratio x k*(orbit x k:ℚ)=(x:ℚ)+additiveCost x k at hx
  rw [hy] at hx
  have he : (2:ℚ)^(σ-1)*((x:ℚ)+additiveCost x k+ratio x k)=
      ((3:ℚ)^σ*ratio x k)*((z:ℚ)+1) := by
    rw [←hx]
    calc
      _ = ratio x k*((2:ℚ)^(σ-1)*((Y:ℚ)+1)) := by ring
      _ = ratio x k*((3:ℚ)^σ*((z:ℚ)+1)) := by rw [←hq]
      _ = _ := by ring
  rw [he]
  have hg : (0:ℚ)<(3:ℚ)^σ*ratio x k := mul_pos (by positivity) (ratio_pos x k)
  constructor
  · intro h
    have hqN : (z:ℚ)+1<(N:ℚ)+1 := by exact_mod_cast (show z+1<N+1 by omega)
    exact mul_lt_mul_of_pos_left hqN hg
  · intro h
    have hqN := (mul_lt_mul_left hg).mp h
    have hlt : (z:ℚ)<N := by linarith
    exact_mod_cast hlt

/-- Known W7 frontier, now obtained parametrically from the certified W6
tail. The local smaller source remains ABOVE the original comparison seed. -/
theorem ancestral_local_capture_overshoots_original (h : ℕ) :
    orbit (43135+262144*h) 1=fch03Seed (3*h) ∧
    orbit (fch03Seed (3*h)) 11=orbit (46063+279936*h) 5 ∧
    43135+262144*h<46063+279936*h ∧
    46063+279936*h<fch03Seed (3*h) := by
  have hf : 3*(43135+262144*h)+1=2^1*fch03Seed (3*h) := by
    unfold fch03Seed
    ring
  have ho : fch03Seed (3*h)%2=1 := by unfold fch03Seed;omega
  have hs := step_eq_of_odd_factor hf ho
  have hc := fch03_family_capture (3*h)
  have hz : 46063+93312*(3*h)=46063+279936*h := by ring
  refine ⟨?_,?_,by omega,?_⟩
  · simpa only [orbit_succ,orbit_zero] using hs
  · simpa only [hz] using hc.2.2.2.2.1
  · unfold fch03Seed
    omega

end CollatzBandExit
