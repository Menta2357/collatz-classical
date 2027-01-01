import TernaryBridge
namespace ParameterDescent701
open Nexo701 TernaryBridge

def D (x : Nat) := (9*x+2)/64
def nextParam (u : Nat) := (D (X u)-2)/3
def Minus (C : Nat → Prop) (u : Nat) := C (Y u) → C (X u)

theorem arithmetic (x : Nat) (g : x%64=14) :
    D x%9=2 ∧ 0<D x ∧ D x<x ∧ 64*(55*D x-2)=9*(55*x-2) := by
  unfold D
  omega

theorem parameter (u : Nat) (g : X u%64=14) :
    X (nextParam u)=D (X u) ∧ nextParam u<u ∧ nextParam u%3=0 := by
  have a := arithmetic (X u) g
  unfold nextParam X at *
  omega

-- EOOOEO
theorem left (x : Nat) (g : x%64=14) : run 6 x=9*D x+2 ∧ trace 6 x=[0,1,1,1,0,1] := by
  let k := x/64
  have e : x=14+64*k := by dsimp [k]; omega
  have h0 : run 0 x=14+64*k := by unfold run; omega
  have p0 : run 0 x%2=0 := by rw [h0]; omega
  have h1 : run 1 x=7+32*k := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 x%2=1 := by rw [h1]; omega
  have h2 : run 2 x=11+48*k := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 x%2=1 := by rw [h2]; omega
  have h3 : run 3 x=17+72*k := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 x%2=1 := by rw [h3]; omega
  have h4 : run 4 x=26+108*k := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 x%2=0 := by rw [h4]; omega
  have h5 : run 5 x=13+54*k := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 x%2=1 := by rw [h5]; omega
  have h6 : run 6 x=20+81*k := by rw [run,h5]; unfold F; split <;> omega
  exact ⟨by rw [h6]; unfold D; omega,by simp only [trace,p0,p1,p2,p3,p4,p5] <;> rfl⟩

-- EEEEEE
theorem right (x : Nat) (g : x%64=14) : run 6 (9*x+2)=D x ∧ trace 6 (9*x+2)=[0,0,0,0,0,0] := by
  let k := x/64
  have e : x=14+64*k := by dsimp [k]; omega
  have h0 : run 0 (9*x+2)=128+576*k := by unfold run; omega
  have p0 : run 0 (9*x+2)%2=0 := by rw [h0]; omega
  have h1 : run 1 (9*x+2)=64+288*k := by rw [run,h0]; unfold F; split <;> omega
  have p1 : run 1 (9*x+2)%2=0 := by rw [h1]; omega
  have h2 : run 2 (9*x+2)=32+144*k := by rw [run,h1]; unfold F; split <;> omega
  have p2 : run 2 (9*x+2)%2=0 := by rw [h2]; omega
  have h3 : run 3 (9*x+2)=16+72*k := by rw [run,h2]; unfold F; split <;> omega
  have p3 : run 3 (9*x+2)%2=0 := by rw [h3]; omega
  have h4 : run 4 (9*x+2)=8+36*k := by rw [run,h3]; unfold F; split <;> omega
  have p4 : run 4 (9*x+2)%2=0 := by rw [h4]; omega
  have h5 : run 5 (9*x+2)=4+18*k := by rw [run,h4]; unfold F; split <;> omega
  have p5 : run 5 (9*x+2)%2=0 := by rw [h5]; omega
  have h6 : run 6 (9*x+2)=2+9*k := by rw [run,h5]; unfold F; split <;> omega
  exact ⟨by rw [h6]; unfold D; omega,by simp only [trace,p0,p1,p2,p3,p4,p5] <;> rfl⟩

private theorem yform (u : Nat) : Y u=9*X u+2 := by unfold Y X; omega

theorem swap (u : Nat) (g : X u%64=14) :
    run 6 (X u)=Y (nextParam u) ∧ run 6 (Y u)=X (nextParam u) := by
  have p := (parameter u g).1
  constructor
  · rw [(left _ g).1,yform,p]
  · rw [yform,(right _ g).1,p]

private theorem compose (n : Nat) (k : Nat) : run (6+k) n=run k (run 6 n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg F ih

theorem twice (u : Nat) (g : X u%64=14) (g' : X (nextParam u)%64=14) :
    run 12 (X u)=X (nextParam (nextParam u)) ∧ run 12 (Y u)=Y (nextParam (nextParam u)) ∧ nextParam (nextParam u)<u := by
  obtain ⟨x,y⟩ := swap u g
  obtain ⟨x',y'⟩ := swap _ g'
  exact ⟨(compose _ 6).trans (by rw [x,y']), (compose _ 6).trans (by rw [y,x']),
    Nat.lt_trans (parameter _ g').2.1 (parameter _ g).2.1⟩

private theorem along {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (k n : Nat) :
    C n ↔ C (run k n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (stable _)

theorem oneTurn {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (u : Nat)
    (g : X u%64=14) (base : Minus C (nextParam u)) : P C u := by
  intro hx
  obtain ⟨x,y⟩ := swap u g
  have h := (along stable 6 _).mp hx
  rw [x] at h
  apply (along stable 6 _).mpr
  rw [y]
  exact base h

theorem twoTurns {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (u : Nat)
    (g : X u%64=14) (g' : X (nextParam u)%64=14) (base : P C (nextParam (nextParam u))) : P C u := by
  intro hx
  obtain ⟨x,y,_⟩ := twice u g g'
  have h := (along stable 12 _).mp hx
  rw [x] at h
  apply (along stable 12 _).mpr
  rw [y]
  exact base h
end ParameterDescent701
