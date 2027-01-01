import R370ShortExchange

namespace R370ShortExchange
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open R370Direct64Classes (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

inductive Arm where
  | left
  | right

def entry : Arm → Nat
  | .left => 796871052230533
  | .right => 383454680186757

def base : Arm → Nat
  | .left => 5397120876215
  | .right => 865698933232

def stride : Arm → Nat
  | .left => 3^27
  | .right => 3^26

def input (a : Arm) : Prog := ⟨entry a,2^50⟩
def target (a : Arm) : Prog := ⟨base a,stride a⟩
def Tower (a : Arm) (k i : Nat) : Prop :=
  ∃ h, i=(input a).at h ∧ Depth k ((target a).at h)

theorem swap50 (a : Arm) (h : Nat) :
    Swap (X ((input a).at h)) (Y ((input a).at h)) 50 ((target a).at h) := by
  let rev : Prog := ⟨W (base a),9*stride a⟩
  have E : rev.at h = W ((target a).at h) := by
    simp only [rev, Prog.at, target, W, Nat.mul_add, ←Nat.mul_assoc]
    omega
  constructor
  · rw [←E, ←xp_at]
    exact meet_sound (xp (input a)) 50 rev 0 (by cases a <;> decide +kernel) h
  · rw [←yp_at]
    exact meet_sound (yp (input a)) 50 (target a) 0 (by cases a <;> decide +kernel) h

theorem towerFirst {a : Arm} {k i : Nat} (t : Tower a k i) :
    First (X i) (Y i) (50+6*k) := by
  obtain ⟨h,rfl,d⟩ := t
  have := d.1
  exact (swap50 a h).prepend (by omega : 0 < 6*k) (shortFirst _ _ d)

theorem towerTransfer {a : Arm} {k i : Nat} (t : Tower a k i) : Transfer i :=
  transferOfHit (towerFirst t).1

private theorem entryBound (a : Arm) : entry a < 2^50 := by cases a <;> decide

theorem disjoint {a b : Arm} {k l i : Nat} (s : Tower a k i) (t : Tower b l i) :
    a=b ∧ k=l := by
  have f := towerFirst s
  have g := towerFirst t
  constructor
  · have residue {j : Arm} {u : Nat} (p : Tower j u i) : i%2^50=entry j := by
      obtain ⟨h,rfl,_⟩ := p
      change (entry j + 2^50*h)%2^50=entry j
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (entryBound j)]
    have eq := (residue s).symm.trans (residue t)
    cases a <;> cases b <;> first | rfl | exact False.elim (by revert eq; decide)
  · by_cases kl : k < l
    · exact (g.2 _ (by omega : 50+6*k < 50+6*l) f.1).elim
    by_cases lk : l < k
    · exact (f.2 _ (by omega : 50+6*l < 50+6*k) g.1).elim
    omega

private theorem subClass (a : Arm) (k : Nat) (hk : 1 ≤ k) :
    ∃ r, r < 2^(6*k) ∧ ∀ h, Depth k ((target a).at h) ↔ h%2^(6*k)=r := by
  have odd : (55*stride a)%2=1 := by cases a <;> decide
  obtain ⟨r,lt,eq⟩ := R370Direct64Classes.oneClass (F (base a)) (55*stride a) (6*k-1) odd
  rw [show 6*k-1+1=6*k by omega] at lt eq
  refine ⟨r,lt,fun h => ?_⟩
  have pos : 0 < base a := by cases a <;> decide
  have val : F ((target a).at h) = F (base a)+(55*stride a)*h := by
    simp only [F, target, Prog.at, Nat.mul_add, ←Nat.mul_assoc]
    omega
  have ha : 0 < (target a).at h := Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)
  rw [Depth, and_iff_right hk, and_iff_right ha, val, eq]

private theorem joinLow (m n a b : Nat) (ha : a<m) (hb : b<n) :
    a+m*b < m*n := by
  have H := Nat.mul_le_mul_left m (show b+1≤n from hb)
  rw [Nat.mul_succ] at H
  omega

-- Lift one class in the free parameter to a full class of original indices.
theorem oneCylinder (a : Arm) (k : Nat) (hk : 1 ≤ k) :
    ∃ R, R < 2^(50+6*k) ∧ ∀ i, Tower a k i ↔ i%2^(50+6*k)=R := by
  obtain ⟨r,lt,eq⟩ := subClass a k hk
  have bound := joinLow _ _ _ _ (entryBound a) lt
  rw [Nat.pow_add]
  refine ⟨entry a+2^50*r,bound,fun i => ?_⟩
  constructor
  · rintro ⟨h,rfl,d⟩
    have H := Nat.mod_add_div h (2^(6*k))
    rw [(eq h).mp d] at H
    change (entry a+2^50*h)%(2^50*2^(6*k))=_
    rw [←H, Nat.mul_add, ←Nat.mul_assoc, ←Nat.add_assoc, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt bound]
  · intro E
    let q := i/(2^50*2^(6*k))
    refine ⟨r+2^(6*k)*q, ?_, (eq _).mpr ?_⟩
    · have H := Nat.mod_add_div i (2^50*2^(6*k))
      rw [E] at H
      change i=entry a+2^50*(r+2^(6*k)*q)
      rw [Nat.mul_add, ←Nat.mul_assoc, ←Nat.add_assoc]
      exact H.symm
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

theorem complete (a : Arm) (k : Nat) (hk : 1 ≤ k) :
    ∃ r, r < 2^(50+6*k) ∧ ∀ v, let i := r+2^(50+6*k)*v
      Tower a k i ∧ First (X i) (Y i) (50+6*k) ∧ Transfer i := by
  obtain ⟨r,lt,eq⟩ := oneCylinder a k hk
  refine ⟨r,lt,fun v => ?_⟩
  have H : Tower a k (r+2^(50+6*k)*v) :=
    (eq _).mpr (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt])
  exact ⟨H,towerFirst H,towerTransfer H⟩

def entry56 : Arm → Nat
  | .left => 60469566114889605
  | .right => 16146053375983493

theorem start56 (a : Arm) : Tower a 1 (entry56 a) := by
  cases a
  · exact ⟨53,by decide +kernel,by unfold Depth R370Direct64Classes.Exact; decide +kernel⟩
  · exact ⟨14,by decide +kernel,by unfold Depth R370Direct64Classes.Exact; decide +kernel⟩

theorem explicit56 (a : Arm) (v : Nat) :
    Tower a 1 (entry56 a + 2^56*v) := by
  obtain ⟨r,_,eq⟩ := oneCylinder a 1 (by decide)
  rw [show 50+6*1=56 by decide] at eq
  rw [eq, Nat.add_mul_mod_self_left]
  exact (eq _).mp (start56 a)

theorem first56 (a : Arm) (v : Nat) :
    let i := entry56 a + 2^56*v
    First (X i) (Y i) 56 ∧ Transfer i := by
  have f := towerFirst (explicit56 a v)
  rw [show 50+6*1=56 by decide] at f
  exact ⟨f,towerTransfer (explicit56 a v)⟩

end R370ShortExchange
