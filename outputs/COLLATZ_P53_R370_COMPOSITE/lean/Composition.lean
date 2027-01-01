import Towers
import R370LocalDensity
namespace Debit
open K2LocalHistory R370LocalDensity
open CentralBridge (LiveNow)
open scoped Classical
noncomputable def flag (p : Prop) : ℚ := if p then 1 else 0
theorem asList (n v : ℕ) (p : ℕ → Prop) :
    C n v p = ((List.range (2^n)).map fun u=>flag (p (u+2^n*v))).sum := by
  suffices ∀ m : ℕ, (((Finset.range m).filter fun u => p (u+2^n*v)).card : ℚ) =
      ((List.range m).map fun u=>flag (p (u+2^n*v))).sum from this _
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.map_append,List.sum_append]
    have hn : m ∉ (Finset.range m).filter (fun u=>p (u+2^n*v)) := by simp
    by_cases h : p (m+2^n*v)
    · rw [if_pos h,Finset.card_insert_of_notMem hn,Nat.cast_add,ih]
      simp [flag,h]
    · rw [if_neg h,ih]
      simp [flag,h]

def hit (n w : ℕ) := LiveNow (J w) ∧ ¬R370O2Band85.Updated (J w) ∧
  R370Multi.iter (3*J w+2) (39+n)=R370Multi.iter (27*J w+20) (39+n)
theorem finite (n v : ℕ) :
    (2:ℚ)^n ≤ C n v (hit n) + C n v (fun w=>veto (J w)) +
      ((List.range (2^n)).map (blockFail n v)).sum := by
  rw [asList,asList,←List.sum_map_add,←List.sum_map_add]
  have z : ((List.range (2^n)).map fun _ => (1:ℚ)).sum = (2:ℚ)^n := by simp
  apply z.symm.le.trans
  apply List.sum_le_sum
  intro u _
  let w := u+2^n*v
  change 1 ≤ flag (hit n w) + flag (veto (J w)) + blockFail n v u
  have E : blockFail n v u = (if R370Multi.iter (3*J w+2) (39+n) =
      R370Multi.iter (27*J w+20) (39+n) then 0 else 1) := rfl
  rw [E]
  unfold flag hit
  rw [←and_assoc,residual]
  split_ifs <;> norm_num; tauto

theorem eventual (hr : ∀ n v, 116≤n → C n v reserve ≤ (2:ℚ)^n*loss)
    (ε : ℚ) (he : 0<ε) :
    ∃ N : ℕ, ∀ n, N≤n → ∀ v, (L-ε)*2^n < C n v (hit n) := by
  obtain ⟨N,h⟩ := eventual_block_defect ε he
  refine ⟨max N 116,fun n hn v=>?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp hn
  linarith only [finite n v, debit (v:=v) b (hr n v b), h n a v]
end Debit
namespace Debit
open K2LocalHistory R370ReserveXVetoAP62
open scoped Classical
set_option maxHeartbeats 1500000
def possible (w : ℕ) := w%256≠32 ∧ w%256≠57 ∧ ¬∀ u<8, clearSeed (J w) u=true
def ReserveGate : Prop := ∀ v : ℕ, v<3^121 → C 116 v possible ≤ (2:ℚ)^116*loss

theorem transport (u v : ℕ) (h : reserve (u+2^116*v)) :
    possible (u+2^116*(v%3^121)) := by
  obtain ⟨a,b,c⟩ := h
  have E : J (u+2^116*v) = J (u+2^116*(v%3^121)) +
      R370ReserveXVetoAP62.modulus*(v/3^121) := by
    conv => lhs; arg 1; arg 2; arg 2; rw [←Nat.mod_add_div v (3^121)]
    unfold J R370ReserveXVetoAP62.modulus
    ring
  have lo (x : ℕ) : (u+2^116*x)%256=u%256 := by
    rw [show (2:ℕ)^116=256*2^108 by decide,mul_assoc,Nat.add_mul_mod_self_left]
  rw [lo] at a b
  unfold possible
  rw [lo]
  exact ⟨a,b,fun ok=>excludeCongruent _ _ (by rw [E,Nat.add_mul_mod_self_left]) ok c⟩

theorem splitBlock (n v : ℕ) (p : ℕ → Prop) :
    C (n+1) v p = C n (2*v) p + C n (2*v+1) p := by
  rw [asList,asList,asList,pow_succ,mul_two,List.range_add,List.map_append,List.sum_append,List.map_map]
  have e (u : ℕ) : u+(2^n+2^n)*v = u+2^n*(2*v) := by ring
  have f (u : ℕ) : 2^n+u+(2^n+2^n)*v = u+2^n*(2*v+1) := by ring
  simp only [Function.comp_def]; rw [show (fun u=>flag (p (2^n+u+(2^n+2^n)*v)))=(fun u=>flag (p (u+2^n*(2*v+1)))) by funext u; rw [f u]]; simp only [e]

theorem allBlocks (g : ReserveGate) (n v : ℕ) (hn : 116≤n) :
    C n v reserve ≤ (2:ℚ)^n*loss := by
  induction n, hn using Nat.le_induction generalizing v with
  | base =>
    apply le_trans _ (g (v%3^121) (Nat.mod_lt _ (by decide)))
    rw [asList,asList]
    apply List.sum_le_sum
    intro u _
    unfold flag
    by_cases h : reserve (u+2^116*v)
    · rw [if_pos h,if_pos (transport u v h)]
    · rw [if_neg h]; split <;> norm_num
  | succ n _ ih =>
    rw [splitBlock,pow_succ]
    linarith only [ih (2*v),ih (2*v+1)]

theorem local_density (g : ReserveGate) (ε : ℚ) (he : 0<ε) :
    ∃ N : ℕ, ∀ n, N≤n → ∀ v, (L-ε)*2^n < C n v (hit n) :=
  eventual (allBlocks g) ε he
end Debit
