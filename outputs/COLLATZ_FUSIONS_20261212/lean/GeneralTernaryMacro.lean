import GeneralHalfCapture
import TernaryInverseLadder

/-! A general half–ternary source for a real maximal-one macro.
The arithmetic terminal equation and its oddness certify the actual word;
no independent itinerary or occurrence is postulated. -/
set_option Elab.async false
namespace CollatzBandExit

private theorem gtm_exact_valuation {x a y : ℕ}
    (hf : 3*x+1=2^a*y) (hy : y%2=1) :
    padicValNat 2 (3*x+1)=a := by
  have hn : y≠0 := by omega
  have hv : padicValNat 2 y=0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  rw [hf,padicValNat.mul (by positivity) hn,
    padicValNat.prime_pow,hv,Nat.add_zero]

private theorem gtm_two_power {a : ℕ} (ha : 1≤a) :
    2^a=2*2^(a-1) := by
  conv_lhs => rw [show a=(a-1)+1 by omega,pow_succ]
  ring

private theorem gtm_four_power {a : ℕ} (ha : 2≤a) :
    2^a=4*2^(a-2) := by
  conv_lhs => rw [show a=(a-2)+2 by omega,pow_add]
  norm_num
  ring

/-- All prefix and final valuations, including m=2,b=2,s=1 boundaries.
The source takes m+s returns and the original macro takes m returns. -/
theorem general_ternary_macro_source {X Y u m b s v z : ℕ}
    (hm : 2≤m) (hb : 2≤b) (hs : 1≤s)
    (hX : X+1=2^m*u) (hu : u%2=1) (hY : Y%2=1)
    (hmacro : 2^b*Y+1=3^m*u) (hdiv : 3^s*v=u)
    (hz : z+1=2^(m+s-1)*v) :
    0<z ∧ z%2=1 ∧ orbit z (m+s)=Y ∧ orbit X m=Y ∧
      (∀ i<m+s-2,valuation z i=1) ∧
      valuation z (m+s-2)=2 ∧ valuation z (m+s-1)=b-1 := by
  have hp3 : 3^m*u=3*(3^(m-1)*u) := by
    conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ]
    ring
  have hKmod : (3^(m-1)*u)%4=3 := by
    have hf : 4*(2^(b-2)*Y)+1=3*(3^(m-1)*u) := by
      calc
        _ = 2^b*Y+1 := by rw [gtm_four_power hb];ring
        _ = _ := hmacro.trans hp3
    omega
  let J : ℕ := (3^(m-1)*u)/2
  have hJ : 2*J+1=3^(m-1)*u := by dsimp [J];omega
  have hJodd : J%2=1 := by dsimp [J];omega
  have hfactor : 3^(m+s-1)*v=2*J+1 := by
    calc
      _ = 3^(m-1)*(3^s*v) := by
        rw [show m+s-1=(m-1)+s by omega,pow_add];ring
      _ = 3^(m-1)*u := by rw [hdiv]
      _ = 2*J+1 := hJ.symm
  obtain ⟨hzpos,hzodd,hzJ,hones,htwo⟩ :=
    ternary_ladder_real_word (by omega : 1≤m+s-1) hJodd hz hfactor
  have hlast : 3*J+1=2^(b-1)*Y := by
    have hf : 2*(2^(b-1)*Y)+1=3*(2*J+1) := by
      calc
        _ = 2^b*Y+1 := by rw [gtm_two_power (by omega : 1≤b)];ring
        _ = _ := hmacro.trans hp3
        _ = _ := by rw [hJ]
    omega
  have hstep := step_eq_of_odd_factor hlast hY
  have hxrun : X+1=2^((m-1)+1)*u := by
    simpa only [show m-1+1=m by omega] using hX
  have hstate := run_terminal_shift hxrun hu
  have hterminal : 3*orbit X (m-1)+1=2^(b+1)*Y := by
    have hf := hmacro.trans hp3
    calc
      _ = 2*(2^b*Y) := by omega
      _ = _ := by rw [pow_succ];ring
  have horiginal : orbit X m=Y := by
    rw [show m=(m-1)+1 by omega,orbit_succ]
    exact step_eq_of_odd_factor hterminal hY
  refine ⟨hzpos,hzodd,?_,horiginal,?_,?_,?_⟩
  · rw [show m+s=(m+s-1)+1 by omega,orbit_succ,hzJ,hstep]
  · intro i hi
    apply hones i
    omega
  · simpa only [show m+s-1-1=m+s-2 by omega] using htwo
  · change padicValNat 2 (3*orbit z (m+s-1)+1)=b-1
    rw [hzJ]
    exact gtm_exact_valuation hlast hY

/-- The arithmetic terminal contract also certifies the ORIGINAL exact word,
with terminal b+1 rather than the source terminal b-1. -/
theorem general_ternary_macro_original_word {X Y u m b : ℕ}
    (hm : 2≤m) (hX : X+1=2^m*u) (hu : u%2=1)
    (hY : Y%2=1) (hmacro : 2^b*Y+1=3^m*u) :
    (∀ i<m-1,valuation X i=1) ∧ valuation X (m-1)=b+1 := by
  have hxrun : X+1=2^((m-1)+1)*u := by
    simpa only [show m-1+1=m by omega] using hX
  have hstate := run_terminal_shift hxrun hu
  have hp3 : 3^m*u=3*(3^(m-1)*u) := by
    conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ]
    ring
  have hf := hmacro.trans hp3
  have hterminal : 3*orbit X (m-1)+1=2^(b+1)*Y := by
    calc
      _ = 2*(2^b*Y) := by omega
      _ = _ := by rw [pow_succ];ring
  constructor
  · intro i hi
    exact run_valuation_one hxrun hu hi
  · unfold valuation
    exact gtm_exact_valuation hterminal hY

/-- Net source identity used by the original-seed historical guard. -/
theorem general_ternary_macro_identity {X u m s v z : ℕ}
    (hm : 2≤m) (hs : 1≤s) (hX : X+1=2^m*u)
    (hdiv : 3^s*v=u) (hz : z+1=2^(m+s-1)*v) :
    3^s*(z+1)=2^(s-1)*(X+1) := by
  calc
    _ = 2^(m+s-1)*(3^s*v) := by rw [hz];ring
    _ = 2^(m+s-1)*u := by rw [hdiv]
    _ = 2^(s-1)*(2^m*u) := by
      rw [show m+s-1=(s-1)+m by omega,pow_add];ring
    _ = _ := by rw [hX]

end CollatzBandExit
