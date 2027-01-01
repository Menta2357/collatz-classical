import Mer319

namespace Mer320
open Mer319 Mer317

theorem absorbing (v : Fin 2) : step (0,0) v = (0,0) := by
  have h : v=0 ∨ v=1 := by omega
  rcases h with rfl|rfl <;> decide

theorem evenZero (L : Nat) (C : Int) (e : C%2=0) :
    step (L,C) 0=(L,C/2) := by
  have a : upper C 0=0 := by simp [upper,e]
  simp [step,a]

theorem evenOne (L : Nat) (C : Int) (e : C%2=0) :
    step (L,C) 1=(L,(3*C-D L)/2) := by
  have a : upper C 1=1 := by simp only [upper,Fin.val_one]; omega
  simp [step,a,D,show 1≤L+1 by omega,show 3*C+1-3^L=3*C-(3^L-1) by omega]

theorem oddDown (n : Nat) (C : Int) (o : C%2≠0) :
    step (n+1,C) 1=(n,(C-3^n)/2) := by
  have a : upper C 1=0 := by simp only [upper,Fin.val_one]; omega
  simp [step,a,show 1≤n+1 by omega]

theorem oddTie (C : Int) (o : C%2≠0) :
    ∃ v : Fin 2, step (0,C) v=(1,(3*(C.natAbs:Int)+1)/2) := by
  by_cases h : C<0
  · have a : upper C 1=0 := by simp only [upper,Fin.val_one]; omega
    refine ⟨1,?_⟩
    simp [step,a,abs_of_neg h]
    omega
  · have a : upper C 0=1 := by simp only [upper,Fin.val_zero]; omega
    refine ⟨0,?_⟩
    simp [step,a,abs_of_nonneg (le_of_not_gt h)]

-- Any property inherited from a single chosen child propagates back from zero.
def Back (P : State → Prop) := ∀ s v, P (step s v) → P s

variable {P : State → Prop} (back : Back P)
include back

theorem excursion (N : Nat) (good : ∀ c : Int, c.natAbs<N → P (0,c))
    (a : Int) (pos : 0<a) (cap : a≤2*(N:Int)) : P (1,a) := by
  induction a using WellFounded.induction (measure (fun x : Int => x.natAbs)).wf with
  | h a ih =>
    by_cases e : a%2=0
    · apply back _ 0
      rw [evenZero 1 a e]
      exact ih (a/2) (show (a/2).natAbs < a.natAbs by omega) (by omega) (by omega)
    · apply back _ 1
      rw [oddDown 0 a e,pow_zero]
      exact good _ (by omega)

theorem tieAll (zero : P (0,0)) (C : Int) : P (0,C) := by
  induction C using WellFounded.induction (measure (fun x : Int => x.natAbs)).wf with
  | h C ih =>
    by_cases z : C=0
    · subst C; exact zero
    by_cases e : C%2=0
    · apply back _ 0
      rw [evenZero 0 C e]
      exact ih (C/2) (show (C/2).natAbs < C.natAbs by omega)
    · obtain ⟨v,hv⟩ := oddTie C e
      apply back _ v
      rw [hv]
      exact excursion back C.natAbs (fun c hc => ih c hc)
        ((3*(C.natAbs:Int)+1)/2) (by omega) (by omega)

theorem allStates (zero : P (0,0)) (L : Nat) (C : Int) : P (L,C) := by
  induction L generalizing C with
  | zero => exact tieAll back zero C
  | succ n lower =>
    induction C using WellFounded.induction (measure (R (n+1))).wf with
    | h C ih =>
      by_cases e : C%2=0
      · have d := descent (L:=n+1) (by omega) C e
        by_cases f : R (n+1) (C/2)<R (n+1) C
        · apply back _ 0
          rw [evenZero _ _ e]
          exact ih _ f
        · apply back _ 1
          rw [evenOne _ _ e]
          exact ih _ (show R (n+1) ((3*C-D (n+1))/2)<R (n+1) C by omega)
      · apply back _ 1
        rw [oddDown _ _ e]
        exact lower _

omit back in
theorem accessible (s : State) : ∃ w : List (Fin 2), w.foldl step s = (0,0) := by
  let Q : State → Prop := fun x => ∃ w : List (Fin 2), w.foldl step x = (0,0)
  have B : Back Q := by
    rintro x v ⟨w,h⟩
    exact ⟨v::w,h⟩
  exact allStates B ⟨[],rfl⟩ s.1 s.2

end Mer320
