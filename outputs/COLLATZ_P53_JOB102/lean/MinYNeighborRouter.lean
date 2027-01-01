import MinY1175FullPhaseCore
import MinYNeighborSignedReturn
namespace MinYNeighborRouter
open MinYWeight1075 MinYNeighborTransition MinYNeighborHeight
open MinYNeighborSecondHeight MinYNeighborReverseRun MinYNeighborSignedReturn
inductive State where
  | neighbor : Nat → State
  | signed : Nat → State
deriving DecidableEq
def Obl (C : Nat → Prop) : State → Prop
  | .neighbor n => Neighbor C n
  | .signed q => Signed C q
def pot : State → Nat
  | .neighbor n => potN n
  | .signed q => potS q
def next : State → Option State
  | .neighbor n =>
    if n%4=1 ∧ 1<n then some (.neighbor (3*(n/4)+1))
    else if n%4=3 then some (.signed (n/4+1))
    else none
  | .signed q =>
    if q%8=1 then some (.neighbor (9*(q/8)+1))
    else if q%8=5 then some (.signed (3*(q/8)+2))
    else none

theorem nextDown (a b : State) (G : next a=some b) : pot b<pot a := by
  cases a with
  | neighbor n =>
    simp only [next] at G
    split at G
    next H =>
      simp at G; subst b
      simp only [pot,potN,potS]
      omega
    next H =>
      split at G
      next H2 =>
        simp at G; subst b
        simp only [pot,potN,potS]
        omega
      next => contradiction
  | signed q =>
    simp only [next] at G
    split at G
    next H =>
      simp at G; subst b
      simp only [pot,potN,potS]
      omega
    next H =>
      split at G
      next H2 =>
        simp at G; subst b
        simp only [pot,potN,potS]
        omega
      next => contradiction

theorem nextSound (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (a b : State)
    (G : next a=some b) : Obl C a ↔ Obl C b := by
  cases a with
  | neighbor n =>
    simp only [next] at G
    split at G
    next H =>
      simp at G; subst b
      unfold Obl
      rw [show n=4*(n/4)+1 by omega] -- avoid rewriting division in rhs
      have K := (descend C I (n/4) (by omega)).1
      -- normalize the quotient on the rewritten RHS
      rw [show (4*(n/4)+1)/4=n/4 by omega]
      exact K
    next H =>
      split at G
      next H2 =>
        simp at G; subst b
        unfold Obl
        have E : n=4*(n/4)+3 := by omega
        conv => lhs; rw [E]
        exact neighborStep C I (n/4)
      next => contradiction
  | signed q =>
    simp only [next] at G
    split at G
    next H =>
      simp at G; subst b
      unfold Obl
      have E : q=8*(q/8)+1 := by omega
      conv => lhs; rw [E]
      exact backNeighbor C I (q/8)
    next H =>
      split at G
      next H2 =>
        simp at G; subst b
        unfold Obl
        have E : q=8*(q/8)+5 := by omega
        conv => lhs; rw [E]
        exact (backSigned C I (q/8)).1
      next => contradiction

def GoodN (n : Nat) : Prop :=
  ∃ h v, 0<v ∧ n=1+4^h*v ∧
  ((3^h*v)%8=3 ∨
    (∃ w l d,1+3^h*v=8*(2+4*w) ∧ 1+3*w=4^l*d ∧ Terminal (3^l*d)) ∨
    (∃ k r u,0<u ∧ 1+3^h*v=4*k+2 ∧ 3*k+3=2^r*u ∧ (3^r*u)%4=3))
def Good : State → Prop
  | .neighbor n => GoodN n
  | .signed _ => False
theorem goodSound (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n)
    (a : State) (H : Good a) : Obl C a := by
  cases a with
  | signed q => exact H.elim
  | neighbor n =>
    obtain ⟨h,v,V,E,G⟩:=H
    change Neighbor C n
    rw [E]
    rcases G with G|⟨w,l,d,A,B,D⟩|⟨k,r,u,U,A,B,D⟩
    · exact directHeight C I h v V G
    · exact secondHeight C I h v w l d V A B D
    · exact neighborReverseHeight C I h v k r u V U A B D

inductive Route : State → Prop where
  | done {a : State} : Good a → Route a
  | step {a b : State} : next a=some b → Route b → Route a
theorem routeSound (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) {a : State} (P : Route a) : Obl C a := by
  induction P with
  | done G => exact goodSound C I _ G
  | step E _ ih => exact (nextSound C I _ _ E).mpr ih
theorem finiteChain (k : Nat) (a : Nat → State)
    (H : ∀ i<k,next (a i)=some (a (i+1))) : k≤pot (a 0) := by
  have B : ∀ i≤k, i+pot (a i)≤pot (a 0) := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro e
      have D := nextDown _ _ (H i (by omega))
      have K := ih (by omega)
      omega
  have K := B k (by omega)
  omega
theorem fullOdd (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (s : Nat)
    (H : Route (.neighbor (MinY1175FullPhase.n s))) :
    C (MinY1175FullPhase.X (MinY1175FullPhase.a (1+2*s))) ↔
      C (MinY1175FullPhase.Y (MinY1175FullPhase.a (1+2*s))) := by
  classical
  refine ⟨(MinY1175FullPhase.oddEquiv C I s).mpr (routeSound C I H),?_⟩
  intro HY
  apply Classical.byContradiction
  intro HX
  exact (MinY1175FullPhase.oddEquiv (fun n=>¬C n) (fun n=>not_congr (I n)) s).mpr
    (routeSound (fun n=>¬C n) (fun n=>not_congr (I n)) H) HX HY
end MinYNeighborRouter
