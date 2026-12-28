import WMinNormalizedRegionCore
namespace MinYRec167NoShort
open WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore
def iter (k : Nat) (n : Nat) : Nat :=
  match k with | 0 => n | k+1 => iter k (F n)
theorem runEval (t k : Nat) (p z : Prog) (H : run p k=some z) : iter k (p.at t)=z.at t := by
  induction k generalizing p with
  | zero =>
    simp [run] at H
    rw [H]
    rfl
  | succ k ih =>
    simp only [run] at H
    split at H
    next E => rw [iter,stepSound p (next p) E t]; exact ih (next p) H
    next E => contradiction
def Hi (n : Nat) := 27*n-1
def hi (p : Prog) : Prog := ⟨Hi p.a,27*p.d⟩
theorem hiAt (p : Prog) (t : Nat) (h : 0<p.a) : (hi p).at t=Hi (p.at t) := by
  simp only [hi,Hi,Prog.at,Nat.mul_add,Nat.mul_assoc]; omega
def Apart (p q : Prog) : Prop := (p.a<q.a ∧ p.d≤q.d) ∨ (q.a<p.a ∧ q.d≤p.d)
instance (p q : Prog) : Decidable (Apart p q) := inferInstanceAs (Decidable ((p.a<q.a ∧ p.d≤q.d) ∨ (q.a<p.a ∧ q.d≤p.d)))
theorem apartAt (p q : Prog) (h : Apart p q) (t : Nat) : p.at t≠q.at t := by
  rcases h with ⟨a,d⟩|⟨a,d⟩
  · have D := Nat.mul_le_mul_right t d
    unfold Prog.at
    omega
  · have D := Nat.mul_le_mul_right t d
    unfold Prog.at
    omega
def checked (p : Prog) (k : Nat) : Bool :=
  match run p k, run (hi p) k with
  | some l,some r => decide (Apart l r ∧ 0<l.a ∧ (k=0 ∨ Apart (hi l) r))
  | _,_ => false
theorem checkedSound (p : Prog) (h : 0<p.a) (k t : Nat) (H : checked p k=true) :
    iter k (p.at t)≠iter k (Hi (p.at t)) ∧
    (0<k → Hi (iter k (p.at t))≠iter k (Hi (p.at t))) := by
  unfold checked at H
  split at H
  next l r L R =>
    have H := of_decide_eq_true H
    have e1 := runEval t k p l L
    have e2 := runEval t k (hi p) r R
    rw [hiAt p t h] at e2
    rw [e1,e2]
    refine ⟨apartAt l r H.1 t,fun pos => ?_⟩
    rw [←hiAt l t H.2.1]
    exact apartAt (hi l) r (H.2.2.resolve_left (by omega)) t
  all_goals contradiction
def e167 : Prog := ⟨10573154,56623104⟩
def e1021 : Prog := ⟨51466143627738218659345188167839549965292898,103325860741318127258056845483579048443510784⟩
theorem check167 : ∀ k : Fin 17, checked e167 k=true := by decide +kernel
theorem check1021 : ∀ k : Fin 17, checked e1021 k=true := by decide +kernel
theorem noShort167 (k t : Nat) (hk : k≤16) :
    iter k (e167.at t)≠iter k (Hi (e167.at t)) ∧
    (0<k → Hi (iter k (e167.at t))≠iter k (Hi (e167.at t))) :=
  checkedSound e167 (by decide) k t (check167 ⟨k,by omega⟩)
theorem noShort1021 (k t : Nat) (hk : k≤16) :
    iter k (e1021.at t)≠iter k (Hi (e1021.at t)) ∧
    (0<k → Hi (iter k (e1021.at t))≠iter k (Hi (e1021.at t))) :=
  checkedSound e1021 (by decide) k t (check1021 ⟨k,by omega⟩)
end MinYRec167NoShort
