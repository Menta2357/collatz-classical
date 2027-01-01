import NexoR370BoundedExtractor
namespace NexoR370BoundedWitness
open Pruned370 Selector370Data Selector370Good
open NexoR370InvariantColor NexoR370ComponentExtractor NexoR370BoundedExtractor
open NexoReserveMinimalOneArm NexoReserveMinimalGate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem reduce_bound (C : Nat→Prop) (inv : ∀ n,C (step n)↔C n)
    (root : Index) (ok : good root root=true) (M : Nat)
    (test : ∀ s, Rem root s → Yval s≤M → CTransfer C (27*s)) :
    ∀ s, Idom root s → Yval s≤M → CTransfer C (27*s) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    rintro ⟨p,v,hp,eq⟩ bound
    cases he : find root p with
    | none => simp [has,he] at hp
    | some e =>
      obtain ⟨ek,valid⟩ := find_valid root root ok p e he
      cases e with
      | rest q =>
        change q=p at ek
        subst q
        exact test s ⟨p,v,he,eq⟩ bound
      | paid r bank =>
        change r.p=p at ek
        simp only [entryOK,Bool.and_eq_true,List.all_eq_true] at valid
        subst s
        rw [←ek]
        apply route_color C inv bank r valid.1 v
        intro t lt dom
        obtain ⟨b,bm,u,te⟩ := dom
        have lt' : t<p.eval v := by rwa [ek] at lt
        have hb : Yval t≤M := by unfold Yval at *; omega
        exact ih t lt' ⟨b,u,valid.2 b bm,te⟩ hb
theorem min_phase (N : Nat) (bad : MinimalBad N) : N%4=3 := by
  have pos := bad.1
  have hN : 1<N := by
    by_cases one : N=1
    · subst N
      exact (bad.2.1 ⟨0,rfl⟩).elim
    · omega
  by_cases even : N%2=0
  · have eq : orbit N 1=N/2 := by simp [step,orbit]; omega
    exact (direct_excludes N ⟨1,by rw [eq]; omega,by rw [eq]; omega⟩ bad).elim
  · by_cases q : N%4=1
    · have eq : orbit N 2=(3*N+1)/4 := by
        simp only [orbit,step]
        have odd : N%2=1 := by omega
        rw [if_pos odd]
        have ev : (3*N+1)/2%2≠1 := by omega
        rw [if_neg ev]
        omega
      exact (direct_excludes N ⟨2,by rw [eq]; omega,by rw [eq]; omega⟩ bad).elim
    · omega
theorem outside_small (N m : Nat) (bad : MinimalBad N) (hp : 0<m) (hl : m<N) : Outside N m := by
  rintro ⟨t,s,H⟩
  apply bad.2.1
  apply (conv_shift N t).mp
  rw [H]
  exact (conv_shift m s).mpr (bad.2.2 m hp hl)
theorem bounded_witness (N : Nat) (bad : MinimalBad N) :
    ∃ s, Rem root s ∧ Outside N (81*s+2) ∧ Join N (729*s+20) ∧ Yval s≤B*N := by
  classical
  by_cases yes : ∃ s, Rem root s ∧ Outside N (81*s+2) ∧ Join N (729*s+20) ∧ Yval s≤B*N
  · exact yes
  · exfalso
    have test : ∀ s, Rem root s → Yval s≤B*N → CTransfer (Outside N) (27*s) := by
      intro s mem bound HX
      change ¬Join N (27*(27*s)+20)
      intro HY
      apply yes
      refine ⟨s,mem,?_,?_,bound⟩
      · simpa [←Nat.mul_assoc] using HX
      · simpa [←Nat.mul_assoc] using HY
    have eq : N=3+4*(N/4) := by have H := min_phase N bad; omega
    obtain ⟨m,hp,hl,H⟩ := all3 (Outside N) (outside_step N) (N/4) (by
      intro s h bound
      obtain ⟨k,used⟩ := h
      rw [←eq] at bound
      exact reduce_bound (Outside N) (outside_step N) root rootGood (B*N) test s
        (covers_sound root _ (Selector370Coverage.allCover k) s used) bound)
    rw [←eq] at hl H
    exact (H (outside_small N m bad hp hl)) ⟨0,0,rfl⟩
#print axioms bounded_witness
end NexoR370BoundedWitness
