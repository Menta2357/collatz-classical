import Mer388

namespace Mer389
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit shortcut shortcut_even shortcut_odd)
open First340 (FirstFail)
open Mer388 (Guard)
open R370GlobalLeastHard (Joined)
open R370XArmDyadicPredecessor (evenRun)

structure Least (N : Nat) : Prop where
  pos : 0 < N
  bad : ¬Converges N
  below : ∀ m : Nat, 0 < m → m < N → Converges m

variable {a i r b N j : Nat}

theorem odd (m : Least N) : N%2=1 := by
  rcases Nat.mod_two_eq_zero_or_one N with e|e
  · have f := shortcut_even e
    have := m.pos
    exact (m.bad ((converges_shift N 1).mp
      (m.below (shortcut N) (by omega) (by omega)))).elim
  · exact e

theorem bound (g : Guard a i r b) (bad : FirstFail a) (m : Least N) :
    N ≤ b := by
  by_contra! h
  exact (Mer388.obstruction g bad).1 (m.below b g.pos h)

theorem price (g : Guard a i r b) (bad : FirstFail a) (m : Least N)
    (cap : Y j ≤ 16*N) : j < a := by
  have h := bound g bad m
  have e := (Mer388.scale g).1
  have low := Nat.mul_le_mul_right b
    (Nat.pow_le_pow_right (by decide : 0<3) g.length)
  have := m.pos
  unfold Y at cap
  omega

theorem veto (g : Guard a i r b) (bad : FirstFail a) (m : Least N)
    (cap : Y j ≤ 16*N) (join : Joined (Y j) N)
    (p : Nat) (pos : 0 < orbit (X j) p) (lt : orbit (X j) p < N) : False := by
  have cx := (converges_shift (X j) p).mp (m.below _ pos lt)
  have cy := bad.2 j (price g bad m cap) cx
  obtain ⟨s,t,eq⟩ := join
  have c := (converges_shift (Y j) s).mpr cy
  rw [eq] at c
  exact m.bad ((converges_shift N t).mp c)

theorem sectionVeto (g : Guard a i r b) (bad : FirstFail a) (m : Least N)
    {w : Nat} (cap : w ≤ 16*N) (join : Joined w N)
    (cheap : w ≤ 9*N ∨ w%2=0) : w%27 ≠ 20 := by
  intro hit
  let j := w/27
  have eq : Y j = w := by unfold Y j; omega
  have line : 9*X j+2=w := by rw [← eq]; unfold X Y; omega
  rw [← eq] at cap join
  rcases cheap with small|even
  · apply veto g bad m cap join 0
    · change 0 < X j
      unfold X
      omega
    · change X j < N
      omega
  · have e := shortcut_even (x:=X j) (by omega)
    have pos : 0 < X j := by unfold X; omega
    rw [eq] at cap
    exact veto g bad m (eq.le.trans cap) join 1
      (show 0 < shortcut (X j) by omega) (show shortcut (X j) < N by omega)

theorem doubles (g : Guard a i r b) (bad : FirstFail a) (m : Least N)
    (l : Nat) (lim : l ≤ 4) : (2^l*N)%27 ≠ 20 := by
  have eq := evenRun l N
  have cap := Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by decide : 0<2) lim)
  apply sectionVeto g bad m (show 2^l*N ≤ 16*N from cap) ⟨l,0,eq⟩
  cases l with
  | zero => left; rw [pow_zero,one_mul]; omega
  | succ l => right; rw [pow_succ, Nat.mul_right_comm]; omega

theorem afterOdd (g : Guard a i r b) (bad : FirstFail a) (m : Least N) :
    shortcut N%27 ≠ 20 ∧ (4*shortcut N)%27 ≠ 20 := by
  have e := shortcut_odd (odd m)
  have := m.pos
  constructor
  · exact sectionVeto g bad m (by omega) ⟨0,1,rfl⟩ (Or.inl (by omega))
  · exact sectionVeto g bad m (by omega) ⟨2,1,evenRun 2 (shortcut N)⟩ (Or.inl (by omega))

theorem excluded (g : Guard a i r b) (bad : FirstFail a) (m : Least N) :
    N%27 ∉ ([20,10,5,16,8,22,4,13,12,21,3] : List Nat) := by
  have h0 : N%27 ≠ 20 := by simpa using doubles g bad m 0 (by decide)
  have h1 : (2*N)%27 ≠ 20 := doubles g bad m 1 (by decide)
  have h2 : (4*N)%27 ≠ 20 := doubles g bad m 2 (by decide)
  have h3 : (8*N)%27 ≠ 20 := doubles g bad m 3 (by decide)
  have h4 : (16*N)%27 ≠ 20 := doubles g bad m 4 (by decide)
  obtain ⟨h5,h6⟩ := afterOdd g bad m
  have e := shortcut_odd (odd m)
  have mul (c : Nat) : c*N%27 = c*(N%27)%27 := by
    exact (Nat.mul_mod c N 27).trans (by rw [Nat.mul_mod c (N%27) 27, Nat.mod_mod])
  have t : 2*shortcut N%27 = (3*(N%27)+1)%27 := by
    rw [e, Nat.add_mod, mul, ← Nat.add_mod]
  have h7 : (3*(N%27)+1)%27 ≠ 13 := by
    rw [← t]
    intro he
    have q := Nat.mul_mod 14 (2*shortcut N) 27
    rw [he, ← Nat.mul_assoc] at q
    change 28*shortcut N%27 = 20 at q
    rw [Nat.mul_mod] at q
    change 1*(shortcut N%27)%27 = 20 at q
    rw [one_mul,Nat.mod_mod] at q
    exact h5 q
  have h8 : (2*(3*(N%27)+1))%27 ≠ 20 := by
    rw [Nat.mul_mod, ← t, ← Nat.mul_mod, ← Nat.mul_assoc]
    exact h6
  rw [mul] at h1 h2 h3 h4
  have table : ∀ x : Fin 27, x.val ≠ 20 → 2*x.val%27 ≠ 20 →
      4*x.val%27 ≠ 20 → 8*x.val%27 ≠ 20 → 16*x.val%27 ≠ 20 →
      (3*x.val+1)%27 ≠ 13 → 2*(3*x.val+1)%27 ≠ 20 →
      x.val ∉ ([20,10,5,16,8,22,4,13,12,21,3] : List Nat) := by decide
  exact table ⟨N%27,by omega⟩ h0 h1 h2 h3 h4 h7 h8

end Mer389
