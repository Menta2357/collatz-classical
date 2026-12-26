import TailTerminalGap4Collapse
import TailTerminalPlusTwo
namespace TailTerminalReverseTwoRouter
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank)
open Rest28Triple (Get)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem factor2 (n : Nat) (hn : 0<n) :
    ∃ k d, 0<d ∧ d%2=1 ∧ n=2^k*d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n%2=0
    · obtain ⟨k,d,hd,od,e⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨k+1,d,hd,od,?_⟩
      calc
        n=2*(n/2) := by omega
        _=2*(2^k*d) := by rw [e]
        _=2^(k+1)*d := by rw [Nat.pow_succ]; ac_rfl
    · exact ⟨0,n,hn,by omega,by simp⟩

private theorem lowBound (k : Nat) (h : k<8) : 3^k≤18*2^k := by
  have E : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases E with H|H|H|H|H|H|H|H <;> subst k <;> decide

theorem low (u : Nat) (hu : 0<u) (high : ¬256∣u+1) :
    (Converges (3*u+2) → Converges u) ∨
      ∃ q, 0<q ∧ 2*q+1≤10*(2*u+1) ∧
        ((Converges (9*q+2) → Converges q) → (Converges (3*u+2) → Converges u)) := by
  obtain ⟨k,d,hd,od,e⟩ := factor2 (u+1) (by omega)
  have kl : k<8 := by
    by_cases H : k<8
    · exact H
    · exfalso
      apply high
      refine ⟨2^(k-8)*d,?_⟩
      calc
        u+1=2^k*d := e
        _=2^(8+(k-8))*d := congrArg (fun z : Nat => 2^z*d) (by omega)
        _=256*(2^(k-8)*d) := by rw [Nat.pow_add,show (2:Nat)^8=256 by decide,Nat.mul_assoc]
  have eu : u=2^k*d-1 := by omega
  have p : 0<3^k*d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  have odd : (3^k*d)%2=1 := by
    rw [Nat.mul_mod,od,Nat.pow_mod]
    simp
  let q := (3^k*d)/4
  have cases : 3^k*d%4=3 ∨ 3^k*d%4=1 := by omega
  rcases cases with H|H
  · have eq : 3^k*d=4*q+3 := by unfold q; omega
    have E := TailTerminalPlusTwo.direct k d q hd eq
    rw [←eu] at E
    left
    intro hc
    have hc' := (converges_shift (3*u+2) (k+2)).mpr hc
    rw [E.2,←E.1] at hc'
    exact (converges_shift u (k+2)).mp hc'
  · have eq : 3^k*d=4*q+1 := by unfold q; omega
    have qp : 0<q := by
      have le : 2^k*d≤3^k*d := Nat.mul_le_mul_right d (Nat.pow_le_pow_left (by decide) k)
      omega
    have le := Nat.mul_le_mul_right d (lowBound k kl)
    rw [Nat.mul_assoc,←e,eq] at le
    have b : 2*q+1≤10*(2*u+1) := by omega
    have E := TailTerminalPlusTwo.ret k d q hd eq
    rw [←eu] at E
    right
    refine ⟨q,qp,b,?_⟩
    intro ih hc
    have hc' := (converges_shift (3*u+2) (k+2)).mpr hc
    rw [E.2] at hc'
    have h := ih hc'
    rw [←E.1] at h
    exact (converges_shift u (k+2)).mp h

theorem router (u outer : Nat) (hu : 0<u)
    (slack : 4096*1024*(2*u+1)<729*newRank outer) (get : Get outer) :
    (Converges (3*u+2) → Converges u) ∨
      ∃ q, 0<q ∧ 2*q+1≤10*(2*u+1) ∧
        ((Converges (9*q+2) → Converges q) → (Converges (3*u+2) → Converges u)) := by
  by_cases h : 256∣u+1
  · exact Or.inl (TailTerminalReverse8.reverse8 u outer h slack get)
  · exact low u hu h
#print axioms factor2
#print axioms low
#print axioms router
end TailTerminalReverseTwoRouter
