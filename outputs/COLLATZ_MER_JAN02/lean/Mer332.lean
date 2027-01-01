import Mer331

namespace Mer332
open TerrasClock Mer325 Mer315
open scoped Classical

def Profile (x y : Nat) : Prop := ∀ t : Nat, orbit x t=1 ↔ orbit y t=1
def First (x t : Nat) : Prop := orbit x t=1 ∧ ∀ s<t, orbit x s≠1

theorem sameFirst {x y : Nat} (h : Profile x y) (t : Nat) :
    First x t ↔ First y t := by
  unfold First
  simp only [ne_eq,h _]

theorem smallControl : orbit 4 3=orbit 5 3 ∧ ¬Profile 4 5 := by
  refine ⟨rfl,fun h => ?_⟩
  exact (by decide : orbit 5 2≠1) ((h 2).mp rfl)

theorem lower (x t : Nat) : x≤2^t*orbit x t := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    rw [orbit_succ,pow_succ,Nat.mul_assoc]
    apply ih.trans
    apply Nat.mul_le_mul_left
    unfold shortcut
    split <;> omega

theorem afterLarge {x y k : Nat} (hx : 2^k<x) (hy : 2^k<y)
    (e : orbit x k=orbit y k) : Profile x y := by
  intro t
  by_cases l : k≤t
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [orbit_add,orbit_add y,e]
  have lt : 2^t≤(2:Nat)^k := Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · intro h
    have a := lower x t
    rw [h,mul_one] at a
    omega
  · intro h
    have a := lower y t
    rw [h,mul_one] at a
    omega

noncomputable def exceptions (x y : Nat → Nat) (a N : Nat) :=
  (Finset.range N).filter (fun t => ¬Profile (x (a+t)) (y (a+t)))

def UniformProfile (x y : Nat → Nat) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ M : Nat, ∀ a N : Nat, M≤N →
    ((exceptions x y a N).card:ℝ) ≤ ε*N

variable {x y : Nat → Nat}

theorem finiteBound (hx : ∀ n, n≤x n) (hy : ∀ n, n≤y n) (k a N : Nat) :
    (exceptions x y a N).card ≤ (window x y k a N).card+(2^k+1) := by
  have sub : exceptions x y a N ⊆ window x y k a N ∪ Finset.range (2^k+1) := by
    intro t ht
    obtain ⟨l,h⟩ := Finset.mem_filter.mp ht
    apply Finset.mem_union.mpr
    by_cases small : t<2^k+1
    · exact .inr (Finset.mem_range.mpr small)
    refine .inl (Finset.mem_filter.mpr ⟨l,fun e => h ?_⟩)
    exact afterLarge (k:=k) (lt_of_lt_of_le (by omega) (hx (a+t)))
      (lt_of_lt_of_le (by omega) (hy (a+t))) e
  simpa only [Finset.card_range] using
    (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

theorem liftProfile (hx : ∀ n, n≤x n) (hy : ∀ n, n≤y n) (sync : Uniform x y) :
    UniformProfile x y := by
  intro ε pos
  have p : 0<ε/2 := by positivity
  obtain ⟨k,g⟩ := sync _ p
  obtain ⟨M,h⟩ := exists_nat_gt (((2^k+1:Nat):ℝ)/(ε/2))
  refine ⟨max M (2^k),?_⟩
  intro a N hn
  obtain ⟨l,r⟩ := max_le_iff.mp hn
  have s := (div_lt_iff₀ p).mp (h.trans_le (Nat.cast_le.mpr l))
  have b := Nat.cast_le (α:=ℝ) |>.mpr (finiteBound hx hy k a N)
  rw [Nat.cast_add] at b
  linarith only [s,b,g a N r]

theorem neighbors (j : Nat) : UniformProfile (fun n => n+j) id :=
  liftProfile (fun n => Nat.le_add_right n j) (fun _ => le_rfl) (Mer325.neighbors j)

theorem triple : UniformProfile (fun n => 3*n) id := by
  have h := Mer325.uniform 0 0 1 0
  have A : val 0 (0+1) = fun n => 3*n := by funext n; simp [val]
  have B : val 0 0 = id := by funext n; simp [val]
  rw [A,B] at h
  exact liftProfile (fun n => by omega) (fun _ => le_rfl) h

end Mer332
