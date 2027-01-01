import Mer512

namespace Mer514
open Mer512 (Accept)
set_option maxHeartbeats 1500000

theorem split {x a k l s : Nat} (ha : a<2^k)
    (h : x ≡ a+2^k*s [MOD 2^(k+l)]) :
    ∃ u, x=a+2^k*u ∧ u ≡ s [MOD 2^l] := by
  rw [Nat.pow_add] at h
  have e := h.of_dvd (dvd_mul_right (2^k) (2^l))
  change x%2^k=(a+2^k*s)%2^k at e
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha] at e
  have eq := Nat.mod_add_div x (2^k)
  rw [e] at eq
  refine ⟨x/2^k,eq.symm,?_⟩
  have f := Nat.ModEq.add_left_cancel' a (show a+2^k*(x/2^k) ≡ a+2^k*s [MOD 2^k*2^l] by
    rw [eq]; exact h)
  change (2^k*(x/2^k))%(2^k*2^l)=(2^k*s)%(2^k*2^l) at f
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at f
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) f

theorem cylinder {r l : Nat} (a : Accept r l) :
    ∀ x, x%2^l=r%2^l → Accept x l := by
  induction a with
  | leaf5 v =>
    intro x h
    have e : x=22+32*(x/32) := by omega
    rw [e]
    exact Accept.leaf5 _
  | leaf11 v =>
    intro x h
    have e : x=390+2048*(x/2048) := by omega
    rw [e]
    exact Accept.leaf11 _
  | step2 s l _ ih =>
    intro x h
    obtain ⟨u,e,f⟩ := split (x:=x) (a:=0) (k:=2) (l:=l) (s:=s) (by decide)
      (by rw [Nat.zero_add]; exact h)
    rw [Nat.zero_add] at e
    rw [e]
    exact Accept.step2 u l (ih _ (f.mul_left 3))
  | step13 s l _ ih =>
    intro x h
    obtain ⟨u,e,f⟩ := split (x:=x) (a:=5510) (k:=13) (l:=l) (s:=s) (by decide) h
    rw [e]
    exact Accept.step13 u l (ih _ ((f.mul_left 243).add_left 163))
  | step14 s l _ ih =>
    intro x h
    obtain ⟨u,e,f⟩ := split (x:=x) (a:=7558) (k:=14) (l:=l) (s:=s) (by decide) h
    rw [e]
    exact Accept.step14 u l (ih _ ((f.mul_left 729).add_left 336))

private theorem compare {r l : Nat} (a : Accept r l) :
    ∀ {x m}, Accept x m → r=x → l=m := by
  induction a with
  | leaf5 v => intro x m b e; cases b <;> omega
  | leaf11 v => intro x m b e; cases b <;> omega
  | step2 s l _ ih =>
    intro x m b e
    cases b with
    | step2 u n c => have := ih c (by omega); omega
    | _ => omega
  | step13 s l _ ih =>
    intro x m b e
    cases b with
    | step13 u n c => have := ih c (by omega); omega
    | _ => omega
  | step14 s l _ ih =>
    intro x m b e
    cases b with
    | step14 u n c => have := ih c (by omega); omega
    | _ => omega

theorem unique {r l m : Nat} (a : Accept r l) (b : Accept r m) : l=m :=
  compare a b rfl

theorem disjoint {r x l m : Nat} (a : Accept r l) (b : Accept x m)
    (h : x%2^l=r%2^l) : l=m := unique (cylinder a x h) b

end Mer514
