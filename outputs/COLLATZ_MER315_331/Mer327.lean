import Mer326

namespace Mer327
open TerrasClock Mer315

theorem budget (J : Nat) :
    ∃ k : Nat, 2*(J+1)*Mer322.count k (0,1)<2^k := by
  obtain ⟨k,h⟩ := Metric.tendsto_atTop.mp (Mer322.tendsto_zero (0,1))
    (1/(2*((J:ℝ)+1))) (by positivity)
  have f := h k le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Mer322.bounds k (0,1)).1] at f
  unfold Mer322.S at f
  have b := (div_lt_div_iff₀ (by positivity) (by positivity)).mp f
  rw [mul_comm,one_mul] at b
  exact ⟨k,by exact_mod_cast b⟩

def edge (k d : Nat) := Mer323.misses k (2^k) (fun a => a+d+1) (fun a => a+d)

theorem edgeBound (k d : Nat) : (edge k d).card ≤ Mer322.count k (0,1) := by
  have h := Mer323.physicalBound k 1 (d+1) d 0 0
  have g : gap (d+1) d 0=1 := by simp [gap]
  have A : val (d+1) (0+0)=fun a => a+d+1 := by funext a; unfold val; ring
  have B : val d 0=fun a => a+d := by funext a; unfold val; ring
  rw [A,B,g,mul_one,one_mul] at h
  exact h

def excluded (k : Nat) : Nat → Finset Nat
  | 0 => ∅
  | J+1 => excluded k J ∪ (edge k J ∪ edge k (J+2^k))

theorem excludedBound (k J : Nat) :
    (excluded k J).card ≤ 2*J*Mer322.count k (0,1) := by
  induction J with
  | zero => simp [excluded]
  | succ J ih =>
    rw [excluded]
    have pair := (Finset.card_union_le _ _).trans
      (Nat.add_le_add (edgeBound k J) (edgeBound k (J+2^k)))
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add ih pair).trans ?_)
    exact le_of_eq (by ring)

theorem samples (k J a : Nat) (lt : a<2^k) (ok : a ∉ excluded k J) :
    ∀ j ≤ J, orbit (a+j) k=orbit a k ∧
      orbit (a+j+2^k) k=orbit (a+2^k) k := by
  induction J with
  | zero =>
    intro j h
    have : j=0 := by omega
    subst j
    simp
  | succ J ih =>
    rw [excluded,Finset.mem_union,Finset.mem_union] at ok
    have old := ih (fun h => ok (.inl h))
    intro j h
    rcases (show j≤J ∨ j=J+1 by omega) with l|rfl
    · exact old j l
    have E (d : Nat) (off : a ∉ edge k d) : orbit (a+d+1) k=orbit (a+d) k := by
      by_contra ne
      exact off (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,ne⟩)
    have f := E J (fun e => ok (.inr (.inl e)))
    have g := E (J+2^k) (fun e => ok (.inr (.inr e)))
    rw [show a+(J+1)=a+J+1 by omega,
        show a+J+1+2^k=a+(J+2^k)+1 by omega,g,←Nat.add_assoc a J (2^k),f]
    exact old J le_rfl

theorem chooseStart (J : Nat) :
    ∃ a k : Nat, a<2^k ∧ a ∉ excluded k J := by
  obtain ⟨k,b⟩ := budget J
  by_contra! h
  have sub : Finset.range (2^k) ⊆ excluded k J := by
    intro a ha
    exact h a k (Finset.mem_range.mp ha)
  have f := (Finset.card_le_card sub).trans (excludedBound k J)
  rw [Finset.card_range] at f
  exact b.not_ge (f.trans (Nat.mul_le_mul_right _ (by omega)))

theorem affine (x k : Nat) :
    ∃ b p : Nat, ∀ u : Nat, orbit (x+2^k*u) k=b+3^p*u := by
  obtain ⟨b,p,h⟩ := prefixOrbit 0 0 k x
  exact ⟨b,p,fun u => by simpa [val] using h u⟩

theorem block (J : Nat) :
    ∃ a k b p : Nat, a<2^k ∧
      ∀ j ≤ J, ∀ u : Nat, orbit (a+j+2^k*u) k=b+3^p*u := by
  obtain ⟨a,k,lt,ok⟩ := chooseStart J
  obtain ⟨b,p,h⟩ := affine a k
  refine ⟨a,k,b,p,lt,?_⟩
  intro j hj u
  obtain ⟨c,r,g⟩ := affine (a+j) k
  obtain ⟨e,f⟩ := samples k J a lt ok j hj
  have A := g 0
  have B := h 0
  have U := g 1
  have V := h 1
  simp only [mul_zero,add_zero,mul_one] at A B U V
  have base : c=b := by omega
  have slope : 3^r=3^p := by omega
  rw [g,base,slope]

theorem reverseThree (x k : Nat) (h : orbit x k%3=0) :
    x=2^k*orbit x k := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    rw [orbit_succ] at h ⊢
    have e : orbit x k%3=0 ∧ orbit x k=2*shortcut (orbit x k) := by
      unfold shortcut at h ⊢
      split at h <;> split <;> omega
    calc
      x = 2^k*orbit x k := ih e.1
      _ = 2^(k+1)*shortcut (orbit x k) := by rw [pow_succ,Nat.mul_assoc,←e.2]

theorem terminalUnit {a k b p : Nat} (h : ∀u:Nat, orbit (a+2^k*u) k=b+3^p*u)
    (pos:0<p) : b%3≠0 := by
  intro bad
  have U := h 0
  have V := h 1
  simp only [mul_zero,add_zero,mul_one] at U V
  have pow3 : 3 ∣ (3:Nat)^p := dvd_pow_self 3 (by omega)
  have rem := Nat.mod_eq_zero_of_dvd pow3
  have A := reverseThree a k (by rw [U,bad])
  have B := reverseThree (a+2^k) k (by rw [V,Nat.add_mod,bad,rem])
  rw [U] at A
  rw [V,Nat.mul_add] at B
  have gt := Nat.mul_lt_mul_of_pos_left (show 1<(3:Nat)^p from one_lt_pow₀ (by decide) (by omega)) (show 0<(2:Nat)^k by positivity)
  rw [Nat.mul_one] at gt
  omega

theorem blockUnit (J : Nat) :
    ∃ a k b p : Nat, a<2^k ∧ (0<p → b%3≠0) ∧
      ∀ j ≤ J, ∀ u : Nat, orbit (a+j+2^k*u) k=b+3^p*u := by
  obtain ⟨a,k,b,p,lt,h⟩ := block J
  exact ⟨a,k,b,p,lt,terminalUnit (a:=a) (k:=k) (b:=b) (p:=p)
    (by simpa using h 0 (Nat.zero_le _)),h⟩

end Mer327
