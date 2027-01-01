import CoberturaInverted

namespace MersenneFirstGate
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add shortcut)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

/-- Each return checks every intermediate value up to the first strict drop. -/
def returnsBelow (bad cut n : Nat) : Nat → Bool
  | 0 => decide (n < cut)
  | fuel+1 => decide (n < cut) ||
      (decide (n ≠ bad) && returnsBelow bad cut (shortcut n) fuel)

def Avoids (bad p : Nat) : Prop := ∀ r, orbit p r ≠ bad

theorem return_sound {fuel bad cut p : Nat} (h : returnsBelow bad cut p fuel = true)
    (lower : ∀ n < cut, Avoids bad n) : Avoids bad p := by
  induction fuel generalizing p with
  | zero =>
    simp [returnsBelow] at h
    exact lower _ h
  | succ fuel ih =>
    simp only [returnsBelow, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with lt | ⟨ne,next⟩
    · exact lower _ lt
    · intro r
      cases r with
      | zero => exact ne
      | succ r =>
        rw [Nat.add_comm r 1,orbit_add]
        exact ih next r

theorem below_sound {bad cap : Nat} (big : 2 < bad)
    (checks : ∀ a : Fin cap, returnsBelow bad (a.val+3) (a.val+3) 60 = true) :
    ∀ p < cap+3, Avoids bad p := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro lt
    by_cases small : p ≤ 2
    · intro r
      have bound : orbit p r ≤ 2 := by
        induction r with
        | zero => exact small
        | succ r hr =>
          change shortcut (orbit p r) ≤ 2
          unfold shortcut
          split <;> omega
      omega
    · have h := checks ⟨p-3,by omega⟩
      simp only [show p-3+3=p by omega] at h
      exact return_sound h (fun n hn => ih n hn (by omega))

theorem below339 : ∀ p < 339, Avoids 3793 p :=
  below_sound (cap:=336) (by decide) (by decide +kernel)

theorem below201 : ∀ p < 201, Avoids 338 p :=
  below_sound (cap:=198) (by decide) (by decide +kernel)

theorem lowerY (j : Nat) (lt : j < 113) : Avoids 3793 (Y j) := by
  have check : ∀ a : Fin 113, returnsBelow 3793 339 (Y a.val) 41 = true :=
    by decide +kernel
  exact return_sound (check ⟨j,lt⟩) below339

def Paid (i p : Nat) : Prop := 0 < p ∧ 9*(p+1) ≤ 16*i
def Source (i p : Nat) : Prop :=
  Paid i p ∨ ∃ j < i, p=X j ∨ p=Y j

theorem forbid_earlier {p n bad h : Nat} (avoid : Avoids bad p) (e : orbit n h=bad)
    (r k : Nat) (le : k ≤ h) : orbit p r ≠ orbit n k := by
  intro meet
  apply avoid (r+(h-k))
  rw [orbit_add,meet,←orbit_add,Nat.add_sub_of_le le,e]

/-- Every meeting with a lower arm or a region source has Y-clock at least 53. -/
theorem first_contact {p r k : Nat} (src : Source 113 p)
    (meet : orbit p r = orbit (Y 113) k) : 53 ≤ k := by
  have avoid : Avoids 3793 p := by
    rcases src with ⟨_,price⟩ | ⟨j,lt,rfl | rfl⟩
    · exact below339 p (by omega)
    · exact below339 _ (by unfold X; omega)
    · exact lowerY j lt
  exact Nat.lt_of_not_ge (fun le => forbid_earlier avoid
    (by decide +kernel : orbit (Y 113) 52=3793) r k le meet)

/-- For region sources alone the first Y-clock is 66. -/
theorem first_paid {p r k : Nat} (src : Paid 113 p)
    (meet : orbit p r = orbit (Y 113) k) : 66 ≤ k := by
  have avoid := below201 p (by have price := src.2; omega)
  exact Nat.lt_of_not_ge (fun le => forbid_earlier avoid
    (by decide +kernel : orbit (Y 113) 65=338) r k le meet)

theorem sharp :
    9*113+7=2^10 ∧ 65 < 113 ∧ Paid 113 (X 65) ∧
    orbit (Y 65) 11 = 5690 ∧ orbit (Y 113) 53 = 5690 ∧
    Paid 113 169 ∧ orbit (Y 113) 66 = 169 ∧ orbit (X 113) 10=1 := by
  unfold Paid
  decide +kernel

/-- Meeting clocks on X and Y are independent. The implication uses only
    the lower meeting and convergence of the independently paid X arm. -/
theorem descend (joined : ∃ a b, orbit (X 65) a = orbit (Y 65) b)
    (companion : Converges (X 65)) :
    ∃ a b, orbit (X 113) a = orbit (Y 113) b := by
  obtain ⟨a,b,e⟩ := joined
  obtain ⟨_,_,_,small,large,_,_,one⟩ := sharp
  have c := (converges_shift (X 65) a).mpr companion
  rw [e] at c
  have y := (converges_shift (Y 65) b).mp c
  have endpt := (converges_shift (Y 65) 11).mpr y
  rw [small,←large] at endpt
  obtain ⟨t,ht⟩ := (converges_shift (Y 113) 53).mp endpt
  exact ⟨10,t,one.trans ht.symm⟩

theorem no_selector_through_42 (corridor : Nat → Prop)
    (subset : ∀ m, corridor m → m%162=4) :
    ¬ (∀ i m : Nat, 4 ≤ m → m%6=4 → ¬corridor m → 9*i+7=2^m →
      ∃ p r k, Source i p ∧ k ≤ m+42 ∧ orbit p r = orbit (Y i) k) := by
  intro sel
  have out : ¬corridor 10 := fun h => (by decide : 10%162≠4) (subset 10 h)
  obtain ⟨p,r,k,src,le,meet⟩ := sel 113 10 (by decide) (by decide) out sharp.1
  have minClock := first_contact src meet
  omega

end MersenneFirstGate
