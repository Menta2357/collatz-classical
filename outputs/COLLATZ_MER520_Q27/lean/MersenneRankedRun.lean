import MersenneFirstGate
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace MersenneRankedRun
open TerrasClock (orbit orbit_add)

variable {q B : Nat} {rank : Fin q → Nat → Nat} {watch : Nat → Prop}

/-- At fixed colour the rank is nondecreasing with physical height.
    The jump lengths and the successive colours are freely chosen. -/
def Ordered (r : Fin q → Nat → Nat) : Prop :=
  ∀ c x y, x ≤ y → r c x ≤ r c y

/-- Only the committed endpoint and any explicitly observed physical states
    have to respect the multiplier. An empty run always makes sense. -/
inductive Run (r : Fin q → Nat → Nat) (B : Nat) (watch : Nat → Prop) :
    Fin q → Nat → Nat → Prop
  | stop (c x) : Run r B watch c x 0
  | jump {c c' : Fin q} {x l k : Nat} (positive : 0 < l)
      (cap : ∀ t ≤ l, t=l ∨ watch (orbit x t) → orbit x t ≤ B*x)
      (drop : r c' (orbit x l) < r c x)
      (rest : Run r B watch c' (orbit x l) k) : Run r B watch c x (l+k)

theorem finite_resource (scores : Nat → Nat) (length : Nat)
    (drop : ∀ j < length, scores (j+1) < scores j) : length ≤ scores 0 := by
  have pay : ∀ j ≤ length, scores j+j ≤ scores 0 := by
    intro j
    induction j with
    | zero => intro; omega
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      have less := drop j hj
      omega
  have final := pay length (Nat.le_refl _)
  omega

private theorem smaller {c : Fin q} {x y : Nat} (ord : Ordered rank)
    (low : rank c y < rank c x) : y ≤ x := by
  exact Nat.le_of_not_gt (fun gt => Nat.not_lt_of_ge (ord c x y gt.le) low)

/-- The set U consists of colours not yet charged. A return to a seen colour
    cannot set a new height record. -/
private theorem charged {c : Fin q} {x k : Nat} (ord : Ordered rank) (b : 1 ≤ B)
    (path : Run rank B watch c x k) (U : Finset (Fin q)) (R : Nat)
    (start : x ≤ R)
    (seen : ∀ a y, a ∉ U → rank a y < rank c x → y ≤ R) :
    ∀ t ≤ k, t=k ∨ watch (orbit x t) → orbit x t ≤ B^(U.card+1)*R := by
  induction path generalizing U R with
  | stop c x =>
    intro t ht _
    have one := Nat.one_le_pow (U.card+1) B b
    have big := Nat.mul_le_mul_right R one
    rw [Nat.one_mul] at big
    rw [show t=0 by omega]
    exact start.trans big
  | @jump c a x l k _ cap drop rest ih =>
    intro t ht wanted
    have grow : R ≤ B*R := by simpa using Nat.mul_le_mul_right R b
    have small : orbit x l ≤ B*R := (cap l (Nat.le_refl _) (Or.inl rfl)).trans
      (Nat.mul_le_mul_left _ start)
    by_cases stop : t ≤ l
    · have h := cap t stop (wanted.imp_left (by omega))
      have pow : B ≤ B^(U.card+1) := by
        simpa using (Nat.pow_le_pow_right b (show 1 ≤ U.card+1 by omega))
      exact h.trans (Nat.mul_le_mul pow start)
    have eq : orbit x t=orbit (orbit x l) (t-l) := by
      rw [←orbit_add,Nat.add_sub_of_le (by omega : l ≤ t)]
    have need : t-l=k ∨ watch (orbit (orbit x l) (t-l)) := by
      rw [←eq]
      exact wanted.imp_left (by omega)
    rw [eq]
    by_cases fresh : a ∈ U
    · have keep : ∀ d y, d ∉ U.erase a →
          rank d y < rank a (orbit x l) → y ≤ B*R := by
        intro d y absent low
        by_cases same : d=a
        · subst d
          exact (smaller ord low).trans small
        · have old : d ∉ U := fun mem => absent (Finset.mem_erase.mpr ⟨same,mem⟩)
          exact (seen d y old (low.trans drop)).trans grow
      have sub := ih (U.erase a) (B*R) small keep (t-l) (by omega) need
      have card := Finset.card_erase_add_one fresh
      rw [card,←Nat.mul_assoc,←Nat.pow_succ] at sub
      exact sub
    · have keep : ∀ d y, d ∉ U → rank d y < rank a (orbit x l) → y ≤ R :=
        fun d y old low => seen d y old (low.trans drop)
      exact ih U R (seen a _ fresh drop) keep (t-l) (by omega) need

theorem global_cap {c : Fin q} {x k : Nat} (ord : Ordered rank) (b : 1 ≤ B)
    (path : Run rank B watch c x k) (t : Nat) (le : t ≤ k)
    (want : t=k ∨ watch (orbit x t)) : orbit x t ≤ B^q*x := by
  let U := (Finset.univ : Finset (Fin q)).erase c
  have old : ∀ a y, a ∉ U → rank a y < rank c x → y ≤ x := by
    intro a y absent low
    have same : a=c := by
      by_contra diff
      exact absent (Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩)
    subst a
    exact smaller ord low
  have card : U.card+1=q := by
    simpa [U] using Finset.card_erase_add_one (Finset.mem_univ c)
  have pay := charged ord b path U x (Nat.le_refl _) old t le want
  rw [card] at pay
  exact pay

end MersenneRankedRun
