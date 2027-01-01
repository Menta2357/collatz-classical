import Mer328

namespace Mer329
open TerrasClock Mer326

theorem halve (x d : Nat) : orbit (2^d*x) d=x := by
  induction d with
  | zero => simp [orbit]
  | succ d ih =>
    rw [Nat.add_comm d 1,orbit_add,pow_add, pow_one,Nat.mul_assoc]
    have h (y : Nat) : orbit (2*y) 1=y := by
      change shortcut (2*y)=y
      unfold shortcut
      split <;> omega
    rw [h,ih]

theorem directedBlock (x J A : Nat) (hx : x%3≠0) :
    ∃ n t : Nat, A<n ∧ ∀ j ≤ J, orbit (n+j) t=x := by
  obtain ⟨a,k,b,p,_,hb,block⟩ := Mer327.blockUnit J
  obtain ⟨d,u,hd,h⟩ := Mer328.direct p b x (b+3^p*(A+1)) hx hb
  have big := (Nat.lt_two_pow_self (n:=d)).trans_le
    (Nat.le_mul_of_pos_right _ (show 0<x by omega))
  have hu : A<u := by
    by_contra! e
    have le := Nat.mul_le_mul_left (3^p) (show u≤A+1 by omega)
    omega
  have le := Nat.le_mul_of_pos_left u (show 0<2^k by positivity)
  refine ⟨a+2^k*u,k+d,by omega,?_⟩
  intro j hj
  rw [show a+2^k*u+j=a+j+2^k*u by omega,orbit_add,block j hj u,h,halve]

theorem laterUnit (x : Nat) (pos : 0<x) : orbit x x%3≠0 := by
  intro bad
  have h := Mer327.reverseThree x x bad
  have p : 0<orbit x x := by
    by_contra! e
    rw [show orbit x x=0 by omega,mul_zero] at h
    omega
  exact (Nat.lt_two_pow_self (n:=x)).not_ge
    ((Nat.le_mul_of_pos_right _ p).trans h.ge)

theorem labelBlock {P : Nat → Prop} (inv : Invariant P) (x J A : Nat) (pos : 0<x) :
    ∃ n : Nat, A<n ∧ ∀ j ≤ J, (P (n+j) ↔ P x) := by
  obtain ⟨n,t,lt,h⟩ := directedBlock _ J A (laterUnit x pos)
  refine ⟨n,lt,?_⟩
  intro j hj
  exact (orbitLabel inv (n+j) t).trans
    ((iff_of_eq (congrArg P (h j hj))).trans (orbitLabel inv x x).symm)

theorem gapsIff {P : Nat → Prop} (inv : Invariant P) :
    BoundedGaps P ↔ ∀ x : Nat, 0<x → P x := by
  constructor
  · rintro ⟨J,g⟩ x pos
    obtain ⟨n,_,h⟩ := labelBlock inv x J 0 pos
    obtain ⟨j,l,p⟩ := g n
    exact (h j l).mp p
  · exact fun h => ⟨1,fun n => ⟨1,le_rfl,h (n+1) (by omega)⟩⟩

def HitsOne (x : Nat) := ∃ t : Nat, orbit x t=1

theorem hitsInvariant : Invariant HitsOne := by
  intro n
  constructor
  · rintro ⟨t,h⟩
    cases t with
    | zero =>
      change n=1 at h
      subst n
      exact ⟨1,rfl⟩
    | succ t =>
      rw [Nat.add_comm t 1,orbit_add] at h
      exact ⟨t,h⟩
  · rintro ⟨t,h⟩
    exact ⟨1+t,by rw [orbit_add]; exact h⟩

theorem hitsGapsIff :
    BoundedGaps HitsOne ↔ ∀ x : Nat, 0<x → ∃ t : Nat, orbit x t=1 :=
  gapsIff hitsInvariant

theorem blocksToOne (J A : Nat) :
    ∃ n t : Nat, A<n ∧ ∀ j ≤ J, orbit (n+j) t=1 :=
  directedBlock 1 J A (by decide)

end Mer329
