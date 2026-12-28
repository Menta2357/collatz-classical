import WMinPhysicalReuseCore
namespace WMinNormalizedRegionCore
open WMinReturn911 WMinPhysicalReuseCore
def next (p : Prog) : Prog :=
  if p.a%2=0 then ⟨p.a/2,p.d/2⟩ else ⟨(3*p.a+1)/2,3*p.d/2⟩
def run (p : Prog) (k : Nat) : Option Prog :=
  match k with
  | 0 => some p
  | k+1 => if stepOK p (next p) then run (next p) k else none
theorem runSound (C : Nat → Prop) (inv : ∀ n,C (F n) ↔ C n)
    (t k : Nat) (p z : Prog) (H : run p k=some z) : C (p.at t) ↔ C (z.at t) := by
  induction k generalizing p with
  | zero =>
    simp [run] at H
    rw [H]
  | succ k ih =>
    simp only [run] at H
    split at H
    next E =>
      have P := stepSound p (next p) E t
      have Q := inv (p.at t)
      rw [P] at Q
      exact Q.symm.trans (ih (next p) H)
    next E => contradiction
structure Leaf where
  bad : Prog
  q : Prog
  clock : Nat
def good (l : Leaf) : Bool :=
  match run l.bad 13, run l.q 5, run l.q l.clock with
  | some a,some b,some z =>
    (a==b) && (0<z.a) && (81*(z.a+1)≤8*l.bad.a) && (81*z.d≤8*l.bad.d)
  | _,_,_ => false
theorem close (l : Leaf) (H : good l=true) (C : Nat → Prop)
    (inv : ∀ n,C (F n) ↔ C n) (t : Nat)
    (region : ∀ n,0<n → 81*(n+1)≤8*l.bad.at t → C n) :
    C (l.bad.at t) := by
  unfold good at H
  split at H
  next a b z A B Z =>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at H
    obtain ⟨⟨⟨E,P⟩,L⟩,D⟩:=H
    have DD := Nat.mul_le_mul_right t D
    have PP : 0<z.at t := by unfold Prog.at; omega
    have LL : 81*(z.at t+1)≤8*l.bad.at t := by
      simp only [Prog.at,Nat.mul_add,Nat.mul_assoc] at DD ⊢
      omega
    exact (runSound C inv t 13 l.bad a A).mpr
      (E ▸ (runSound C inv t 5 l.q b B).mp ((runSound C inv t l.clock l.q z Z).mpr (region _ PP LL)))
  all_goals contradiction
end WMinNormalizedRegionCore
