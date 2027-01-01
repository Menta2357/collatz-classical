import Lean

namespace P53MixedReturns

def step (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1)/2

def walk : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => walk n (step x)

def First (x t : Nat) : Prop :=
  walk t x = 1 ∧ ∀ j, j < t → walk j x ≠ 1

theorem walk_add (k l x : Nat) : walk (k+l) x = walk l (walk k x) := by
  induction k generalizing x with
  | zero => simp [walk]
  | succ k ih =>
    rw [Nat.succ_add]
    change walk (k+l) (step x) = walk l (walk k (step x))
    exact ih (step x)

private theorem cycle_bound : ∀ n : Nat, walk n 1 ≤ 2 ∧ walk n 2 ≤ 2
  | 0 => by decide
  | n+1 => by
    change walk n (step 1) ≤ 2 ∧ walk n (step 2) ≤ 2
    rw [show step 1 = 2 by decide, show step 2 = 1 by decide]
    exact ⟨(cycle_bound n).2, (cycle_bound n).1⟩

theorem split_clock {x t k : Nat} (h : First x t) (big : 2 < walk k x) :
    ∃ r, First (walk k x) r ∧ t = k+r := by
  have hk : k ≤ t := by
    by_cases hgood : k ≤ t
    · exact hgood
    · have e : k = t+(k-t) := by omega
      have bound : walk k x ≤ 2 := by
        calc
          walk k x = walk (t+(k-t)) x := congrArg (fun u => walk u x) e
          _ = walk (k-t) (walk t x) := walk_add t (k-t) x
          _ = walk (k-t) 1 := congrArg (walk (k-t)) h.1
          _ ≤ 2 := (cycle_bound _).1
      omega
  have e : t = k+(t-k) := by omega
  refine ⟨t-k, ⟨?_, ?_⟩, e⟩
  · rw [← walk_add, ← e]
    exact h.1
  · intro j hj
    rw [← walk_add]
    exact h.2 _ (by omega)

private theorem armX6 (n : Nat) : walk 6 (110+192*n) = 47+81*n := by
  have h0 : step (110+192*n) = 55+96*n := by
    unfold step
    rw [if_pos (show (110+192*n) % 2 = 0 by omega)]
    omega
  have h1 : step (55+96*n) = 83+144*n := by
    unfold step
    rw [if_neg (show (55+96*n) % 2 ≠ 0 by omega)]
    omega
  have h2 : step (83+144*n) = 125+216*n := by
    unfold step
    rw [if_neg (show (83+144*n) % 2 ≠ 0 by omega)]
    omega
  have h3 : step (125+216*n) = 188+324*n := by
    unfold step
    rw [if_neg (show (125+216*n) % 2 ≠ 0 by omega)]
    omega
  have h4 : step (188+324*n) = 94+162*n := by
    unfold step
    rw [if_pos (show (188+324*n) % 2 = 0 by omega)]
    omega
  have h5 : step (94+162*n) = 47+81*n := by
    unfold step
    rw [if_pos (show (94+162*n) % 2 = 0 by omega)]
    omega
  rw [walk, h0, walk, h1, walk, h2, walk, h3, walk, h4, walk, h5]
  rfl

private theorem armY6 (n : Nat) : walk 6 (38+64*n) = 17+27*n := by
  have h0 : step (38+64*n) = 19+32*n := by
    unfold step
    rw [if_pos (show (38+64*n) % 2 = 0 by omega)]
    omega
  have h1 : step (19+32*n) = 29+48*n := by
    unfold step
    rw [if_neg (show (19+32*n) % 2 ≠ 0 by omega)]
    omega
  have h2 : step (29+48*n) = 44+72*n := by
    unfold step
    rw [if_neg (show (29+48*n) % 2 ≠ 0 by omega)]
    omega
  have h3 : step (44+72*n) = 22+36*n := by
    unfold step
    rw [if_pos (show (44+72*n) % 2 = 0 by omega)]
    omega
  have h4 : step (22+36*n) = 11+18*n := by
    unfold step
    rw [if_pos (show (22+36*n) % 2 = 0 by omega)]
    omega
  have h5 : step (11+18*n) = 17+27*n := by
    unfold step
    rw [if_neg (show (11+18*n) % 2 ≠ 0 by omega)]
    omega
  rw [walk, h0, walk, h1, walk, h2, walk, h3, walk, h4, walk, h5]
  rfl

private theorem armX7 (n : Nat) : walk 7 (38+384*n) = 26+243*n := by
  have h0 : step (38+384*n) = 19+192*n := by
    unfold step
    rw [if_pos (show (38+384*n) % 2 = 0 by omega)]
    omega
  have h1 : step (19+192*n) = 29+288*n := by
    unfold step
    rw [if_neg (show (19+192*n) % 2 ≠ 0 by omega)]
    omega
  have h2 : step (29+288*n) = 44+432*n := by
    unfold step
    rw [if_neg (show (29+288*n) % 2 ≠ 0 by omega)]
    omega
  have h3 : step (44+432*n) = 22+216*n := by
    unfold step
    rw [if_pos (show (44+432*n) % 2 = 0 by omega)]
    omega
  have h4 : step (22+216*n) = 11+108*n := by
    unfold step
    rw [if_pos (show (22+216*n) % 2 = 0 by omega)]
    omega
  have h5 : step (11+108*n) = 17+162*n := by
    unfold step
    rw [if_neg (show (11+108*n) % 2 ≠ 0 by omega)]
    omega
  have h6 : step (17+162*n) = 26+243*n := by
    unfold step
    rw [if_neg (show (17+162*n) % 2 ≠ 0 by omega)]
    omega
  rw [walk, h0, walk, h1, walk, h2, walk, h3, walk, h4, walk, h5, walk, h6]
  rfl

private theorem armY7 (n : Nat) : walk 7 (14+128*n) = 10+81*n := by
  have h0 : step (14+128*n) = 7+64*n := by
    unfold step
    rw [if_pos (show (14+128*n) % 2 = 0 by omega)]
    omega
  have h1 : step (7+64*n) = 11+96*n := by
    unfold step
    rw [if_neg (show (7+64*n) % 2 ≠ 0 by omega)]
    omega
  have h2 : step (11+96*n) = 17+144*n := by
    unfold step
    rw [if_neg (show (11+96*n) % 2 ≠ 0 by omega)]
    omega
  have h3 : step (17+144*n) = 26+216*n := by
    unfold step
    rw [if_neg (show (17+144*n) % 2 ≠ 0 by omega)]
    omega
  have h4 : step (26+216*n) = 13+108*n := by
    unfold step
    rw [if_pos (show (26+216*n) % 2 = 0 by omega)]
    omega
  have h5 : step (13+108*n) = 20+162*n := by
    unfold step
    rw [if_neg (show (13+108*n) % 2 ≠ 0 by omega)]
    omega
  have h6 : step (20+162*n) = 10+81*n := by
    unfold step
    rw [if_pos (show (20+162*n) % 2 = 0 by omega)]
    omega
  rw [walk, h0, walk, h1, walk, h2, walk, h3, walk, h4, walk, h5, walk, h6]
  rfl

private theorem armX11 (n : Nat) : walk 11 (6089+6144*n) = 6506+6561*n := by
  have h0 : step (6089+6144*n) = 9134+9216*n := by
    unfold step
    rw [if_neg (show (6089+6144*n) % 2 ≠ 0 by omega)]
    omega
  have h1 : step (9134+9216*n) = 4567+4608*n := by
    unfold step
    rw [if_pos (show (9134+9216*n) % 2 = 0 by omega)]
    omega
  have h2 : step (4567+4608*n) = 6851+6912*n := by
    unfold step
    rw [if_neg (show (4567+4608*n) % 2 ≠ 0 by omega)]
    omega
  have h3 : step (6851+6912*n) = 10277+10368*n := by
    unfold step
    rw [if_neg (show (6851+6912*n) % 2 ≠ 0 by omega)]
    omega
  have h4 : step (10277+10368*n) = 15416+15552*n := by
    unfold step
    rw [if_neg (show (10277+10368*n) % 2 ≠ 0 by omega)]
    omega
  have h5 : step (15416+15552*n) = 7708+7776*n := by
    unfold step
    rw [if_pos (show (15416+15552*n) % 2 = 0 by omega)]
    omega
  have h6 : step (7708+7776*n) = 3854+3888*n := by
    unfold step
    rw [if_pos (show (7708+7776*n) % 2 = 0 by omega)]
    omega
  have h7 : step (3854+3888*n) = 1927+1944*n := by
    unfold step
    rw [if_pos (show (3854+3888*n) % 2 = 0 by omega)]
    omega
  have h8 : step (1927+1944*n) = 2891+2916*n := by
    unfold step
    rw [if_neg (show (1927+1944*n) % 2 ≠ 0 by omega)]
    omega
  have h9 : step (2891+2916*n) = 4337+4374*n := by
    unfold step
    rw [if_neg (show (2891+2916*n) % 2 ≠ 0 by omega)]
    omega
  have h10 : step (4337+4374*n) = 6506+6561*n := by
    unfold step
    rw [if_neg (show (4337+4374*n) % 2 ≠ 0 by omega)]
    omega
  rw [walk, h0, walk, h1, walk, h2, walk, h3, walk, h4, walk, h5, walk, h6, walk, h7, walk, h8, walk, h9, walk, h10]
  rfl

private theorem armY11 (n : Nat) : walk 11 (2031+2048*n) = 2170+2187*n := by
  have h0 : step (2031+2048*n) = 3047+3072*n := by
    unfold step
    rw [if_neg (show (2031+2048*n) % 2 ≠ 0 by omega)]
    omega
  have h1 : step (3047+3072*n) = 4571+4608*n := by
    unfold step
    rw [if_neg (show (3047+3072*n) % 2 ≠ 0 by omega)]
    omega
  have h2 : step (4571+4608*n) = 6857+6912*n := by
    unfold step
    rw [if_neg (show (4571+4608*n) % 2 ≠ 0 by omega)]
    omega
  have h3 : step (6857+6912*n) = 10286+10368*n := by
    unfold step
    rw [if_neg (show (6857+6912*n) % 2 ≠ 0 by omega)]
    omega
  have h4 : step (10286+10368*n) = 5143+5184*n := by
    unfold step
    rw [if_pos (show (10286+10368*n) % 2 = 0 by omega)]
    omega
  have h5 : step (5143+5184*n) = 7715+7776*n := by
    unfold step
    rw [if_neg (show (5143+5184*n) % 2 ≠ 0 by omega)]
    omega
  have h6 : step (7715+7776*n) = 11573+11664*n := by
    unfold step
    rw [if_neg (show (7715+7776*n) % 2 ≠ 0 by omega)]
    omega
  have h7 : step (11573+11664*n) = 17360+17496*n := by
    unfold step
    rw [if_neg (show (11573+11664*n) % 2 ≠ 0 by omega)]
    omega
  have h8 : step (17360+17496*n) = 8680+8748*n := by
    unfold step
    rw [if_pos (show (17360+17496*n) % 2 = 0 by omega)]
    omega
  have h9 : step (8680+8748*n) = 4340+4374*n := by
    unfold step
    rw [if_pos (show (8680+8748*n) % 2 = 0 by omega)]
    omega
  have h10 : step (4340+4374*n) = 2170+2187*n := by
    unfold step
    rw [if_pos (show (4340+4374*n) % 2 = 0 by omega)]
    omega
  rw [walk, h0, walk, h1, walk, h2, walk, h3, walk, h4, walk, h5, walk, h6, walk, h7, walk, h8, walk, h9, walk, h10]
  rfl


inductive Return : Nat → Nat → Nat → Prop where
  | six (n : Nat) : Return (38+64*n) (17+27*n) 6
  | seven (n : Nat) : Return (14+128*n) (10+81*n) 7
  | eleven (n : Nat) : Return (2031+2048*n) (2170+2187*n) 11

theorem paths {y z k : Nat} (r : Return y z k) :
    walk k (3*y-4) = 3*z-4 ∧ walk k y = z := by
  cases r with
  | six n =>
    constructor
    · rw [show 3*(38+64*n)-4 = 110+192*n by omega,
        show 3*(17+27*n)-4 = 47+81*n by omega]
      exact armX6 n
    · exact armY6 n
  | seven n =>
    constructor
    · rw [show 3*(14+128*n)-4 = 38+384*n by omega,
        show 3*(10+81*n)-4 = 26+243*n by omega]
      exact armX7 n
    · exact armY7 n
  | eleven n =>
    constructor
    · rw [show 3*(2031+2048*n)-4 = 6089+6144*n by omega,
        show 3*(2170+2187*n)-4 = 6506+6561*n by omega]
      exact armX11 n
    · exact armY11 n

theorem strict_clock {y z k t : Nat} (r : Return y z k)
    (h : First (3*y-4) t) : ∃ t', First (3*z-4) t' ∧ t' < t := by
  have hk : 0 < k := by cases r <;> omega
  have hz : 2 < 3*z-4 := by cases r <;> omega
  have e := (paths r).1
  obtain ⟨t', h', sum⟩ := split_clock h (by rw [e]; exact hz)
  rw [e] at h'
  exact ⟨t', h', by omega⟩

theorem growing_return (n : Nat) : 2031+2048*n < 2170+2187*n := by omega

theorem no_infinite_mixture (y k : Nat → Nat)
    (hstep : ∀ n, Return (y n) (y (n+1)) (k n))
    {t : Nat} (h : First (3*y 0-4) t) : False := by
  have bound : ∀ n, ∃ t', First (3*y n-4) t' ∧ t'+n ≤ t := by
    intro n
    induction n with
    | zero => exact ⟨t,h,by omega⟩
    | succ n ih =>
      obtain ⟨u,hu,ub⟩ := ih
      obtain ⟨v,hv,lt⟩ := strict_clock (hstep n) hu
      exact ⟨v,hv,by omega⟩
  obtain ⟨v, _, contra⟩ := bound (t+1)
  omega

#print axioms paths
#print axioms strict_clock
#print axioms growing_return
#print axioms no_infinite_mixture

end P53MixedReturns
