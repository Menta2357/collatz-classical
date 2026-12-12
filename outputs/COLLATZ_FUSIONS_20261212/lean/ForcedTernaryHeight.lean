import UV258PhysicalSource
import HalfReentryIntegration

set_option Elab.async false
namespace CollatzBandExit

private theorem fch03_step_factor (n k : ℕ) :
    2^valuation n k*orbit n (k+1)=3*orbit n k+1 := by
  exact step_factor (orbit n k)

private theorem fch03_prefix_affine {n : ℕ}
    (h0 : valuation n 0=1) (h1 : valuation n 1=1)
    (h2 : valuation n 2=1) (h3 : valuation n 3=1)
    (h4 : valuation n 4=1) (h5 : valuation n 5=2)
    (h6 : valuation n 6=3) :
    128*orbit n 6=729*n+665 ∧ 1024*orbit n 7=2187*n+2123 := by
  have f0 := orbit_factor n 0
  have f1 := orbit_factor n 1
  have f2 := orbit_factor n 2
  have f3 := orbit_factor n 3
  have f4 := orbit_factor n 4
  have f5 := orbit_factor n 5
  have f6 := orbit_factor n 6
  simp only [orbit_zero] at f0
  rw [h0] at f0
  rw [h1] at f1
  rw [h2] at f2
  rw [h3] at f3
  rw [h4] at f4
  rw [h5] at f5
  rw [h6] at f6
  clear h0 h1 h2 h3 h4 h5 h6
  norm_num at f0 f1 f2 f3 f4 f5 f6
  have ha : (128:ℚ)*(orbit n 6:ℚ)=729*(n:ℚ)+665 := by simp only [orbit_succ,orbit_zero];linarith
  have hy : (1024:ℚ)*(orbit n 7:ℚ)=2187*(n:ℚ)+2123 := by simp only [orbit_succ,orbit_zero];linarith
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hy⟩

private theorem fch03_regeneration_core {n A Y : ℕ}
    (ha : 128*A=729*n+665) (hy : 1024*Y=2187*n+2123) :
    padicValNat 3 (A+1)=0 ∧ padicValNat 3 (Y+1)=1 := by
  have hAmod : (A+1)%3=2 := by omega
  have hYmod : Y%9=5 := by omega
  clear ha hy
  have hA : padicValNat 3 (A+1)=0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  let q := (Y+1)/3
  have hq : Y+1=3*q ∧ q%3=2 := by dsimp [q];omega
  have hqzero : q≠0 := by omega
  have hv : padicValNat 3 q=0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  refine ⟨hA,?_⟩
  rw [hq.1,padicValNat.mul (by omega) hqzero,padicValNat.self (by omega : 1<(3:ℕ)),hv]

/-- A physical terminal-two prefix followed by a valuation-three return
regenerates exactly one factor3; it is not inherited reserve. -/
theorem fch03_regeneration {n : ℕ}
    (h0 : valuation n 0=1) (h1 : valuation n 1=1)
    (h2 : valuation n 2=1) (h3 : valuation n 3=1)
    (h4 : valuation n 4=1) (h5 : valuation n 5=2)
    (h6 : valuation n 6=3) :
    padicValNat 3 (orbit n 6+1)=0 ∧ padicValNat 3 (orbit n 7+1)=1 := by
  obtain ⟨ha,hy⟩ := fch03_prefix_affine h0 h1 h2 h3 h4 h5 h6
  exact fch03_regeneration_core ha hy

private theorem fch03_source_core {n Y q : ℕ} (hn : 0<n)
    (hy : 1024*Y=2187*n+2123) (hq : Y=128*q+79) :
    ∃ z:ℕ,0<z ∧ z%2=1 ∧ z<n ∧ orbit z 5=orbit Y 4 ∧
      2*n+1<Y ∧ Y<3*n+2 := by
  have hYmod : Y%3=2 := by
    have hmod := congrArg (fun x:ℕ => x%3) hy
    norm_num [Nat.mul_mod,Nat.add_mod] at hmod
    exact hmod
  have hqmod : q%3=2 := by clear hn hy;omega
  let r := q/3
  have hqr : q=3*r+2 := by dsimp [r];clear hn hy hq hYmod;omega
  have hXu : Y+1=16*(24*r+21) := by
    calc
      _ = 128*q+80 := by rw [hq]
      _ = _ := by rw [hqr];ring
  have hu : (24*r+21)%8=5 := by norm_num [Nat.add_mod,Nat.mul_mod]
  have hdiv : 3^1*(8*r+7)=24*r+21 := by norm_num;ring
  have hz : (128*r+111)+1=2^(1+3)*(8*r+7) := by norm_num;ring
  have hc := uv258_physical_source (by norm_num : 1≤1) hXu hu hdiv hz
  have hzlt : 128*r+111<n := by nlinarith only [hy,hq,hqr,hn]
  have hlo : 2*n+1<Y := by nlinarith only [hy,hn]
  have hhi : Y<3*n+2 := by nlinarith only [hy,hn]
  refine ⟨128*r+111,hc.1,hc.2.1,hzlt,?_,hlo,hhi⟩
  simpa using hc.2.2.1

/-- The eleven physical valuations force the source below the ORIGINAL seed.
Height is derived here, rather than supplied as an extra hypothesis. -/
theorem fch03_word_forces_capture {n : ℕ} (hn : 0<n)
    (h0 : valuation n 0=1) (h1 : valuation n 1=1)
    (h2 : valuation n 2=1) (h3 : valuation n 3=1)
    (h4 : valuation n 4=1) (h5 : valuation n 5=2)
    (h6 : valuation n 6=3) (h7 : valuation n 7=1)
    (h8 : valuation n 8=1) (h9 : valuation n 9=1)
    (h10 : valuation n 10=3) :
    2*n+1<orbit n 7 ∧ orbit n 7<3*n+2 ∧ smallerSourceExit n := by
  obtain ⟨_ha,hy⟩ := fch03_prefix_affine h0 h1 h2 h3 h4 h5 h6
  have v0 : valuation (orbit n 7) 0=1 := by simpa [valuation_shift] using h7
  have v1 : valuation (orbit n 7) 1=1 := by simpa [valuation_shift] using h8
  have v2 : valuation (orbit n 7) 2=1 := by simpa [valuation_shift] using h9
  have v3 : valuation (orbit n 7) 3=3 := by simpa [valuation_shift] using h10
  obtain ⟨q,hq⟩ := lowBand_macro42_shape v0 v1 v2 v3
  obtain ⟨z,hpos,hodd,hlt,hmeet,hlo,hhi⟩ := fch03_source_core hn hy hq
  have he : orbit n 11=orbit z 5 := by
    rw [show 11=7+4 by omega,orbit_shift]
    exact hmeet.symm
  exact ⟨hlo,hhi,z,11,5,hpos,hodd,hlt,he⟩

/-- Late transport keeps the originN and its entire historical ledger.
A local W6 prefix does not assert this guard is automatically paid. -/
theorem fch03_late_guard {N p X z : ℕ}
    (hx : orbit N p=X) (hz : 1024*z=729*X+25) :
    z<N ↔ 729*((N:ℚ)+additiveCost N p)+25*ratio N p <
      1024*(N:ℚ)*ratio N p := by
  have hg : (0:ℚ)<ratio N p := ratio_pos N p
  have hid := weighted_identity N p
  change ratio N p*(orbit N p:ℚ)=(N:ℚ)+additiveCost N p at hid
  rw [hx] at hid
  have hzq : (1024:ℚ)*z=729*(X:ℚ)+25 := by exact_mod_cast hz
  have he : 729*((N:ℚ)+additiveCost N p)+25*ratio N p=
      (1024*(z:ℚ))*ratio N p := by
    rw [←hid]
    calc
      _ = (729*(X:ℚ)+25)*ratio N p := by ring
      _ = _ := by rw [←hzq]
  rw [he]
  constructor
  · intro h
    have hq : (z:ℚ)<N := by exact_mod_cast h
    exact mul_lt_mul_of_pos_right (by linarith : 1024*(z:ℚ)<1024*(N:ℚ)) hg
  · intro h
    have hh := (mul_lt_mul_right hg).mp h
    have hq : (z:ℚ)<N := by linarith
    exact_mod_cast hq

/-- Once m≥7 the exponential comparison stays on the adverse side. -/
theorem fch03_large_macro_power (m : ℕ) (hm : 7≤m) :
    2^(m+4)<(3:ℕ)^m := by
  have hpow : ∀ t:ℕ,2^(7+t+4)<(3:ℕ)^(7+t) := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
      have he : 7+(t+1)+4=(7+t+4)+1 := by omega
      have he3 : 7+(t+1)=(7+t)+1 := by omega
      rw [he,he3,pow_succ (2:ℕ) (7+t+4),pow_succ (3:ℕ) (7+t)]
      have hh : 0<(3:ℕ)^(7+t) := by positivity
      omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hm
  simpa only [ht] using hpow t

/-- Exact height cutoff from the physical affine source identities. -/
theorem fch03_height_cutoff {m u n z : ℕ} (hm : 4≤m) (hu : 0<u)
    (hn : n+1=2^m*u) (hz : 16*z+11=3^m*u) :
    (z<n ↔ m≤6) ∧ (7≤m → n<z) := by
  by_cases hsmall : m≤6
  · have hh : z<n := by
      interval_cases m <;> norm_num at hn hz <;> omega
    exact ⟨by simp [hh,hsmall],by omega⟩
  · have hlarge : 7≤m := by omega
    have hp := fch03_large_macro_power m hlarge
    have hp4 : 2^(m+4)=16*2^m := by rw [pow_add];norm_num;ring
    have hmul := Nat.mul_lt_mul_of_pos_right hp hu
    rw [hp4,Nat.mul_assoc,←hn,←hz] at hmul
    have hh : n<z := by omega
    exact ⟨by omega,fun _ => hh⟩

/-- The complete physical infinite W6 cylinder. -/
def fch03Seed (t : ℕ) : ℕ := 64703+131072*t

def fch03State (t : ℕ) : ℕ → ℕ
  | 0 => fch03Seed t
  | 1 => 97055+196608*t
  | 2 => 145583+294912*t
  | 3 => 218375+442368*t
  | 4 => 327563+663552*t
  | 5 => 491345+995328*t
  | 6 => 368509+746496*t
  | 7 => 138191+279936*t
  | 8 => 207287+419904*t
  | 9 => 310931+629856*t
  | 10 => 466397+944784*t
  | 11 => 174899+354294*t
  | _ => 0

def fch03Word : ℕ → ℕ
  | 0 | 1 | 2 | 3 | 4 | 7 | 8 | 9 => 1
  | 5 => 2
  | 6 | 10 => 3
  | _ => 0

private theorem fch03_factor (t j : ℕ) (hj : j<11) :
    3*fch03State t j+1=2^fch03Word j*fch03State t (j+1) ∧
      fch03State t (j+1)%2=1 := by
  constructor
  · interval_cases j <;> norm_num [fch03State,fch03Seed,fch03Word] <;> ring
  · interval_cases j <;> norm_num [fch03State,fch03Seed,Nat.add_mod,Nat.mul_mod]

theorem fch03_physical_prefix (t : ℕ) :
    ∀ j:ℕ,j≤11 → orbit (fch03Seed t) j=fch03State t j := by
  intro j
  induction j with
  | zero => intro _;rfl
  | succ j ih =>
    intro hj
    rw [orbit_succ,ih (by omega)]
    have hf := fch03_factor t j (by omega)
    exact step_eq_of_odd_factor hf.1 hf.2

theorem fch03_physical_word (t : ℕ) {j : ℕ} (hj : j<11) :
    valuation (fch03Seed t) j=fch03Word j := by
  unfold valuation
  rw [fch03_physical_prefix t j (by omega)]
  have hf := fch03_factor t j hj
  have hn : fch03State t (j+1)≠0 := by omega
  have hv : padicValNat 2 (fch03State t (j+1))=0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  rw [hf.1,padicValNat.mul (by positivity) hn,padicValNat.prime_pow,hv,Nat.add_zero]

theorem fch03_no_descent (t : ℕ) {j : ℕ} (hj : 1≤j) (hj11 : j≤11) :
    fch03Seed t<orbit (fch03Seed t) j := by
  rw [fch03_physical_prefix t j hj11]
  interval_cases j <;> norm_num [fch03Seed,fch03State] <;> omega

theorem fch03_family_capture (t : ℕ) :
    0<46063+93312*t ∧ (46063+93312*t)%2=1 ∧
    46063+93312*t<fch03Seed t ∧
    fch03Seed t<69095+139968*t ∧
    orbit (fch03Seed t) 11=orbit (46063+93312*t) 5 ∧
    orbit (fch03Seed t) 11=174899+354294*t := by
  have hXu : (138191+279936*t)+1=16*(8637+17496*t) := by ring
  have hu : (8637+17496*t)%8=5 := by omega
  have hdiv : 3^1*(2879+5832*t)=8637+17496*t := by norm_num;ring
  have hz : (46063+93312*t)+1=2^(1+3)*(2879+5832*t) := by norm_num;ring
  have hc := uv258_physical_source (by norm_num : 1≤1) hXu hu hdiv hz
  have hp7 := fch03_physical_prefix t 7 (by omega)
  have hp11 := fch03_physical_prefix t 11 (by omega)
  change orbit (fch03Seed t) 7=138191+279936*t at hp7
  change orbit (fch03Seed t) 11=174899+354294*t at hp11
  have hmeet : orbit (fch03Seed t) 11=orbit (46063+93312*t) 5 := by
    rw [show 11=7+4 by omega,orbit_shift,hp7]
    simpa using hc.2.2.1.symm
  refine ⟨hc.1,hc.2.1,?_,?_,hmeet,hp11⟩ <;> unfold fch03Seed <;> omega

theorem fch03_family_exit (t : ℕ) : smallerSourceExit (fch03Seed t) := by
  obtain ⟨hp,ho,hl,_hh,hm,_he⟩ := fch03_family_capture t
  exact ⟨46063+93312*t,11,5,hp,ho,hl,hm⟩

theorem fch03_family_founded (t : ℕ)
    (hsmaller : ∀ a<fch03Seed t,0<a → a%2=1 → reachesOne a) :
    reachesOne (fch03Seed t) :=
  reaches_one_of_smaller_source_exit hsmaller (fch03_family_exit t)

/-- The original ledger at the regeneration checkpoint and the encounter. -/
theorem fch03_family_costs (t : ℕ) :
    ratio (fch03Seed t) 7=(1024/2187:ℚ) ∧
    additiveCost (fch03Seed t) 7=(2123/2187:ℚ) ∧
    ratio (fch03Seed t) 11=(65536/177147:ℚ) ∧
    additiveCost (fch03Seed t) 11=(238523/177147:ℚ) := by
  have h0 := fch03_physical_word t (j:=0) (by omega)
  have h1 := fch03_physical_word t (j:=1) (by omega)
  have h2 := fch03_physical_word t (j:=2) (by omega)
  have h3 := fch03_physical_word t (j:=3) (by omega)
  have h4 := fch03_physical_word t (j:=4) (by omega)
  have h5 := fch03_physical_word t (j:=5) (by omega)
  have h6 := fch03_physical_word t (j:=6) (by omega)
  have h7 := fch03_physical_word t (j:=7) (by omega)
  have h8 := fch03_physical_word t (j:=8) (by omega)
  have h9 := fch03_physical_word t (j:=9) (by omega)
  have h10 := fch03_physical_word t (j:=10) (by omega)
  have hs7 : valuationSum (fch03Seed t) 7=10 := by
    norm_num [valuationSum,h0,h1,h2,h3,h4,h5,h6,fch03Word]
  have hs11 : valuationSum (fch03Seed t) 11=16 := by
    norm_num [valuationSum,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,fch03Word]
  have hg7 : ratio (fch03Seed t) 7=(1024/2187:ℚ) := by
    unfold ratio;rw [hs7];norm_num
  have hg11 : ratio (fch03Seed t) 11=(65536/177147:ℚ) := by
    unfold ratio;rw [hs11];norm_num
  have hi7 := weighted_identity (fch03Seed t) 7
  have hi11 := weighted_identity (fch03Seed t) 11
  change ratio (fch03Seed t) 7*(orbit (fch03Seed t) 7:ℚ)=
    (fch03Seed t:ℚ)+additiveCost (fch03Seed t) 7 at hi7
  change ratio (fch03Seed t) 11*(orbit (fch03Seed t) 11:ℚ)=
    (fch03Seed t:ℚ)+additiveCost (fch03Seed t) 11 at hi11
  rw [hg7,fch03_physical_prefix t 7 (by omega)] at hi7
  rw [hg11,fch03_physical_prefix t 11 (by omega)] at hi11
  norm_num [fch03State,fch03Seed] at hi7 hi11
  refine ⟨hg7,?_,hg11,?_⟩ <;> unfold fch03Seed <;> linarith

end CollatzBandExit
