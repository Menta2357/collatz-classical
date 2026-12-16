import SharpeTerrasCore

/-! Individual ORIGINAL-source history for the total shortcut mapF.
The time index counts every Terras step, and oddCount counts the actual
odd source states at indices0..t-1. This namespace has its own g/cost;
no accelerated odd-return clock or shared ratio across originals is used.
No occupation estimate, convergence premise or activation is asserted. -/
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2048
namespace CollatzShortcut

def oddCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => oddCount n t + if (Collatz.terras_iter t n)%2=1 then 1 else 0

noncomputable def g (n t : ℕ) : ℚ := (2:ℚ)^t/(3:ℚ)^(oddCount n t)

noncomputable def cost (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | t+1 => cost n t + if (Collatz.terras_iter t n)%2=1 then g n t/3 else 0

noncomputable def margin (n t : ℕ) : ℚ := (n:ℚ)*(g n t-1)-cost n t

@[simp] theorem oddCount_zero (n : ℕ) : oddCount n 0=0 := rfl
@[simp] theorem cost_zero (n : ℕ) : cost n 0=0 := rfl
@[simp] theorem g_zero (n : ℕ) : g n 0=1 := by simp [g,oddCount]

theorem g_pos (n t : ℕ) : 0<g n t := by
  unfold g
  exact div_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)

theorem oddCount_succ_odd (n t : ℕ) (h : (Collatz.terras_iter t n)%2=1) :
    oddCount n (t+1)=oddCount n t+1 := by
  simp only [oddCount,if_pos h]

theorem oddCount_succ_even (n t : ℕ) (h : (Collatz.terras_iter t n)%2=0) :
    oddCount n (t+1)=oddCount n t := by
  have hn : ¬(Collatz.terras_iter t n)%2=1 := by omega
  simp only [oddCount,if_neg hn,Nat.add_zero]

theorem g_succ_odd (n t : ℕ) (h : (Collatz.terras_iter t n)%2=1) :
    g n (t+1)=(2/3:ℚ)*g n t := by
  unfold g
  rw [oddCount_succ_odd n t h,pow_succ,pow_succ]
  calc
    _ = ((2:ℚ)^t/(3:ℚ)^(oddCount n t))*(2/3)  := mul_div_mul_comm ((2:ℚ)^t) 2 ((3:ℚ)^(oddCount n t)) 3
    _ = _ := mul_comm _ _

theorem g_succ_even (n t : ℕ) (h : (Collatz.terras_iter t n)%2=0) :
    g n (t+1)=2*g n t := by
  unfold g
  rw [oddCount_succ_even n t h,pow_succ]
  ring

theorem cost_succ_odd (n t : ℕ) (h : (Collatz.terras_iter t n)%2=1) :
    cost n (t+1)=cost n t+g n t/3 := by
  simp only [cost,if_pos h]

theorem cost_succ_even (n t : ℕ) (h : (Collatz.terras_iter t n)%2=0) :
    cost n (t+1)=cost n t := by
  have hn : ¬(Collatz.terras_iter t n)%2=1 := by omega
  simp only [cost,if_neg hn,add_zero]

theorem cost_nonneg (n t : ℕ) : 0≤cost n t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rcases Nat.mod_two_eq_zero_or_one (Collatz.terras_iter t n) with he | ho
    · rw [cost_succ_even n t he]
      exact ih
    · rw [cost_succ_odd n t ho]
      exact add_nonneg ih (div_nonneg (g_pos n t).le (by norm_num))

/-- One exact physical shortcut step, including even sources andF1=2. -/
theorem weighted_step (n t : ℕ) :
    g n (t+1)*(Collatz.terras_iter (t+1) n:ℚ)=
      g n t*(Collatz.terras_iter t n:ℚ)+
        if (Collatz.terras_iter t n)%2=1 then g n t/3 else 0 := by
  rcases Nat.mod_two_eq_zero_or_one (Collatz.terras_iter t n) with he | ho
  · have hn : ¬(Collatz.terras_iter t n)%2=1 := by omega
    have hf : (2:ℚ)*(Collatz.terras (Collatz.terras_iter t n):ℚ)=
        (Collatz.terras_iter t n:ℚ) := by
      exact_mod_cast Collatz.two_mul_terras_even (Collatz.terras_iter t n) he
    rw [Collatz.terras_iter_succ',g_succ_even n t he,if_neg hn,add_zero]
    calc
      _ = g n t*(2*(Collatz.terras (Collatz.terras_iter t n):ℚ)) := by ring
      _ = _ := by rw [hf]
  · have hf : (2:ℚ)*(Collatz.terras (Collatz.terras_iter t n):ℚ)=
        3*(Collatz.terras_iter t n:ℚ)+1 := by
      exact_mod_cast Collatz.two_mul_terras_odd (Collatz.terras_iter t n) ho
    rw [Collatz.terras_iter_succ',g_succ_odd n t ho,if_pos ho]
    calc
      _ = g n t/3*(2*(Collatz.terras (Collatz.terras_iter t n):ℚ)) := by ring
      _ = g n t/3*(3*(Collatz.terras_iter t n:ℚ)+1) := by rw [hf]
      _ = _ := by ring

/-- Exact affine identity on the ORIGINAL n scale; no additive term is dropped. -/
theorem weighted_identity (n t : ℕ) :
    g n t*(Collatz.terras_iter t n:ℚ)=(n:ℚ)+cost n t := by
  induction t with
  | zero => simp [g,oddCount,cost,Collatz.terras_iter]
  | succ t ih =>
    rw [weighted_step,ih]
    change (n:ℚ)+cost n t+
        (if (Collatz.terras_iter t n)%2=1 then g n t/3 else 0)=
      (n:ℚ)+(cost n t+(if (Collatz.terras_iter t n)%2=1 then g n t/3 else 0))
    ring

/-- Split the real odd SOURCE-state sequence at the actual checkpointp. -/
theorem oddCount_shift (n p q : ℕ) :
    oddCount n (p+q)=oddCount n p+oddCount (Collatz.terras_iter p n) q := by
  induction q with
  | zero => simp only [Nat.add_zero,oddCount_zero]
  | succ q ih =>
    change oddCount n (p+q)+(if (Collatz.terras_iter (p+q) n)%2=1 then 1 else 0)=
      oddCount n p+(oddCount (Collatz.terras_iter p n) q+
        (if (Collatz.terras_iter q (Collatz.terras_iter p n))%2=1 then 1 else 0))
    rw [ih,Collatz.terras_iter_add]
    omega

theorem g_shift (n p q : ℕ) :
    g n (p+q)=g n p*g (Collatz.terras_iter p n) q := by
  unfold g
  rw [oddCount_shift n p q,pow_add,pow_add]
  exact mul_div_mul_comm ((2:ℚ)^p) ((2:ℚ)^q)
    ((3:ℚ)^(oddCount n p)) ((3:ℚ)^(oddCount (Collatz.terras_iter p n) q))

/-- The local tail cost is multiplied by the COMPLETE prefix ratio. -/
theorem cost_shift (n p q : ℕ) :
    cost n (p+q)=cost n p+g n p*cost (Collatz.terras_iter p n) q := by
  have hglobal := weighted_identity n (p+q)
  have hprefix := weighted_identity n p
  have hlocal := weighted_identity (Collatz.terras_iter p n) q
  rw [g_shift,←Collatz.terras_iter_add p q n] at hglobal
  apply add_left_cancel (a := (n:ℚ))
  calc
    (n:ℚ)+cost n (p+q)=
        g n p*g (Collatz.terras_iter p n) q*
          (Collatz.terras_iter q (Collatz.terras_iter p n):ℚ) := hglobal.symm
    _ = g n p*(g (Collatz.terras_iter p n) q*
        (Collatz.terras_iter q (Collatz.terras_iter p n):ℚ)) := by ring
    _ = g n p*((Collatz.terras_iter p n:ℚ)+cost (Collatz.terras_iter p n) q) := by
      rw [hlocal]
    _ = g n p*(Collatz.terras_iter p n:ℚ)+
        g n p*cost (Collatz.terras_iter p n) q := by ring
    _ = (n:ℚ)+cost n p+g n p*cost (Collatz.terras_iter p n) q := by rw [hprefix]
    _ = (n:ℚ)+(cost n p+g n p*cost (Collatz.terras_iter p n) q) := by ring

theorem margin_identity (n t : ℕ) :
    margin n t=g n t*((n:ℚ)-(Collatz.terras_iter t n:ℚ)) := by
  have hi := weighted_identity n t
  unfold margin
  nlinarith only [hi]

theorem descent_iff_margin_pos (n t : ℕ) :
    Collatz.terras_iter t n<n ↔ 0<margin n t := by
  rw [margin_identity]
  constructor
  · intro h
    have hq : (Collatz.terras_iter t n:ℚ)<(n:ℚ) := by exact_mod_cast h
    exact mul_pos (g_pos n t) (sub_pos.mpr hq)
  · intro h
    have hq : (Collatz.terras_iter t n:ℚ)<(n:ℚ) := by nlinarith [g_pos n t]
    exact_mod_cast hq

/-- Exact descent guard, not a theorem that it eventually activates. -/
theorem descent_iff_paid (n t : ℕ) :
    Collatz.terras_iter t n<n ↔ cost n t<(n:ℚ)*(g n t-1) := by
  have hm := descent_iff_margin_pos n t
  unfold margin at hm
  constructor <;> intro h
  · have hp := hm.mp h
    linarith
  · apply hm.mpr
    linarith

/-- Integer dominance retains the nonnegative additive contribution.
The count is the actual count of this SAME individual original n. -/
theorem affine_lower_bound (n t : ℕ) :
    3^(oddCount n t)*n≤2^t*Collatz.terras_iter t n := by
  have hi := weighted_identity n t
  have hc := cost_nonneg n t
  have hw : (n:ℚ)≤g n t*(Collatz.terras_iter t n:ℚ) := by
    rw [hi]
    linarith
  have hdiv : (n:ℚ)≤((2:ℚ)^t*(Collatz.terras_iter t n:ℚ))/(3:ℚ)^(oddCount n t) := by
    calc _ ≤ g n t*(Collatz.terras_iter t n:ℚ) := hw
         _ = _ := by unfold g; ring
  have hp : (0:ℚ)<(3:ℚ)^(oddCount n t) := by positivity
  have hs := (le_div_iff₀ hp).mp hdiv
  have hs' : (3:ℚ)^(oddCount n t)*(n:ℚ)≤
      (2:ℚ)^t*(Collatz.terras_iter t n:ℚ) := by
    calc _ = (n:ℚ)*(3:ℚ)^(oddCount n t) := mul_comm _ _
         _ ≤ _ := hs
  exact_mod_cast hs'

/-- Zero odd count forces every exact odd cost increment to be absent. -/
theorem cost_eq_zero_of_noOdd (n t : ℕ) : oddCount n t=0 → cost n t=0 := by
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro hzero
    by_cases ho : (Collatz.terras_iter t n)%2=1
    · simp only [oddCount,if_pos ho] at hzero
      omega
    · have hp : oddCount n t=0 := by
        simpa only [oddCount,if_neg ho,Nat.add_zero] using hzero
      simpa only [cost,if_neg ho,ih hp,add_zero]

theorem g_of_noOdd (n t : ℕ) (h : oddCount n t=0) : g n t=(2:ℚ)^t := by
  simp only [g,h,pow_zero,div_one]

/-- Exact halving, derived from the actual count, including total-map0. -/
theorem noOdd_exact_halves (n t : ℕ) (h : oddCount n t=0) :
    2^t*Collatz.terras_iter t n=n := by
  have hi := weighted_identity n t
  rw [g_of_noOdd n t h,cost_eq_zero_of_noOdd n t h,add_zero] at hi
  exact_mod_cast hi

/-- An earlier count cannot exceed the actual full finite count. -/
theorem oddCount_prefix_le (n i t : ℕ) (hi : i≤t) : oddCount n i≤oddCount n t := by
  have hs := oddCount_shift n i (t-i)
  rw [show i+(t-i)=t by omega] at hs
  omega

theorem noOdd_prefix_exact_halves (n t i : ℕ) (h : oddCount n t=0) (hi : i≤t) :
    2^i*Collatz.terras_iter i n=n := by
  have hp := oddCount_prefix_le n i t hi
  have hz : oddCount n i=0 := by omega
  exact noOdd_exact_halves n i hz

end CollatzShortcut
