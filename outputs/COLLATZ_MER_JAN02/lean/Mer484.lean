import Mer483

namespace Mer484
open TerrasClock Mer480 Mer481 Mer482

def stage (t : Nat) (P : Nat → Bool) (x : Nat) := bad t x || P (orbit x t)

def Reach (h t : Nat) (J : List Nat) : Prop :=
  ∀ x, 2^h≤x → x<2^(h+1) → bad t x=false →
    0<orbit x t ∧ (orbit x t).log2 ∈ J

theorem union (xs : List Nat) (P Q R : Nat → Bool)
    (sub : ∀ x ∈ xs, P x=true → Q x=true ∨ R x=true) :
    (xs.filter P).length ≤ (xs.filter Q).length + (xs.filter R).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have prev := ih (fun y hy => sub y (by simp [hy]))
    have here := sub x (by simp)
    cases p : P x <;> cases q : Q x <;> cases r : R x <;>
      simp [List.filter_cons,p,q,r] at here ⊢ <;> omega

theorem firstFail (h t : Nat) (J : List Nat) (P : Nat → Bool) (reach : Reach h t J) :
    (band (stage t P) h).length ≤ (band (bad t) h).length +
      countHit h t (J.flatMap (band P)) := by
  apply union
  intro x hx fail
  have limits := List.mem_range'_1.mp hx
  rcases Bool.or_eq_true_iff.mp fail with now|later
  · exact Or.inl now
  cases b : bad t x with
  | true => exact Or.inl rfl
  | false =>
    have dest := reach x limits.1 (by rw [Nat.pow_succ]; omega) b
    exact Or.inr (decide_eq_true ((Mer481.member J P _).mpr ⟨later,dest⟩))

theorem root (h t r U V n a : Nat) (hu : 1≤U) (hv : t+2≤V) (hn : n≤V)
    (sq : 2^(2*r)*a^2 ≤ n*(3*U)*(t+2)*4^h) :
    2^r*a ≤ 2*V*U*2^h := by
  have grow : 3*U ≤ 4*(U*U) := by
    have := Nat.mul_le_mul_right U hu
    omega
  have b : (2^r*a)^2 ≤ (2*V*U*2^h)^2 := by
    rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm r 2]
    apply Nat.le_trans sq
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hn grow) hv))
    rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm h 2,Nat.pow_mul 2 2]
    simp only [Nat.pow_two]
    apply Nat.le_of_eq
    rw [show 4=2*2 by decide]
    ac_rfl
  exact Nat.le_of_not_gt (fun g => Nat.not_lt_of_ge b (Nat.pow_lt_pow_left g (by decide)))

theorem transport (h t r U V : Nat) (J : List Nat) (P : Nat → Bool)
    (le : t≤h) (hu : 1≤U) (hv : t+2≤V) (len : J.length≤V)
    (size : ∀ j ∈ J, 2^(2*r)*(band P j).length ≤ 3*U*2^j) :
    2^r*countHit h t (J.flatMap (band P)) ≤ 2*V*U*2^h :=
  root h t r U V J.length _ hu hv len (filtered h t _ _ le J P size)

theorem step (h t r U V : Nat) (J : List Nat) (P : Nat → Bool)
    (le : t≤h) (hr : 350*r≤t/1000) (hu : 1≤U) (hv : t+2≤V)
    (len : J.length≤V) (reach : Reach h t J)
    (size : ∀ j ∈ J, 2^(2*r)*(band P j).length ≤ 3*U*2^j) :
    2^r*(band (stage t P) h).length ≤ (2+2*V*U)*2^h := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (firstFail h t J P reach))
  rw [Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add (dyadic h t r le hr) (transport h t r U V J P le hu hv len size)

theorem iterate (h t r U V : Nat) (J : List Nat) (P : Nat → Bool)
    (le : t≤h) (hr : 350*r≤t/1000) (hu : 1≤U) (hv : t+2≤V)
    (len : J.length≤V) (reach : Reach h t J)
    (size : ∀ j ∈ J, 2^(2*r)*(band P j).length ≤ 3*U*2^j) :
    2^r*(band (stage t P) h).length ≤ 3*(V*U)*2^h := by
  apply Nat.le_trans (step h t r U V J P le hr hu hv len reach size)
  apply Nat.mul_le_mul_right
  have := Nat.mul_le_mul (show 2≤V by omega) hu
  rw [Nat.mul_assoc]
  omega

end Mer484
