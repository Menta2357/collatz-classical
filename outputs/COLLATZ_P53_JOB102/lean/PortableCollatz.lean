import Lean
namespace PortableCollatz
def F (n : Nat) := if n%2=0 then n/2 else (3*n+1)/2
structure Prog where
  a : Nat
  d : Nat
deriving DecidableEq
def Prog.at (p : Prog) (w : Nat) := p.a+p.d*w
def step (p : Prog) : Option Prog :=
  if p.d%2=0 then
    if p.a%2=0 then some ⟨p.a/2,p.d/2⟩
    else some ⟨(3*p.a+1)/2,3*(p.d/2)⟩
  else none
def run (p : Prog) : Nat → Option Prog
  | 0 => some p
  | k+1 => (step p).bind (fun q => run q k)
theorem stepSound (p q : Prog) (w : Nat) (H : step p=some q) : F (p.at w)=q.at w := by
  unfold step at H
  split at H
  next D =>
    have E : p.at w=p.a+2*(p.d/2*w) := by
      unfold Prog.at
      rw [←Nat.mul_assoc,show 2*(p.d/2)=p.d by omega]
    split at H
    next A =>
      cases H
      unfold F
      rw [E,if_pos (by omega : (p.a+2*(p.d/2*w))%2=0)]
      simp only [Prog.at]
      omega
    next A =>
      cases H
      unfold F
      rw [E,if_neg (by omega : (p.a+2*(p.d/2*w))%2≠0)]
      simp only [Prog.at,Nat.mul_assoc]
      omega
  next => contradiction
theorem runSound (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n)
    (w k : Nat) (p q : Prog) (H : run p k=some q) : C (p.at w) ↔ C (q.at w) := by
  induction k generalizing p with
  | zero =>
    simp only [run] at H
    cases H
    rfl
  | succ k ih =>
    simp only [run] at H
    cases E : step p with
    | none => rw [E] at H;contradiction
    | some r =>
      rw [E] at H
      change run r k=some q at H
      have K:=I (p.at w)
      rw [stepSound p r w E] at K
      exact K.symm.trans (ih r H)
end PortableCollatz
