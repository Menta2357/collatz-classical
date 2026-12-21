import NineCRT

namespace CentralDomain
open NineCRT (origin idx D Tri)
set_option maxHeartbeats 1000000

def Branches (u : Nat) : Prop :=
  (∃ t, u = 6+9*t) ∨ (∃ t, u = 11+27*t) ∨ (∃ t, u = 27+81*t)

private theorem extract (x b m q v : Nat) (hb : b<m)
    (e : x+m*q=b+m*v) : ∃ t, x=b+m*t := by
  have h : q≤v := by
    by_cases h : q≤v
    · exact h
    · have h' := Nat.mul_le_mul_left m (show v+1≤q by omega)
      rw [Nat.mul_add, Nat.mul_one] at h'
      omega
  refine ⟨v-q, ?_⟩
  refine Nat.add_right_cancel (m:=m*q) ?_
  rw [e,Nat.add_assoc,← Nat.mul_add,Nat.sub_add_cancel h]

theorem exactTri (u : Nat) : Tri u ↔ Branches u := by
  unfold Tri idx Branches
  constructor
  · intro guard
    rcases guard with h|h|h
    · left
      have e := Nat.mod_add_div (1653+4096*u) 9
      rw [h] at e
      exact extract u 6 9 (184+455*u) ((1653+4096*u)/9) (by decide) (by omega)
    · right; left
      have e := Nat.mod_add_div (1653+4096*u) 27
      rw [h] at e
      exact extract u 11 27 (603+1517*u) (10*((1653+4096*u)/27)) (by decide) (by omega)
    · right; right
      have e := Nat.mod_add_div (1653+4096*u) 81
      rw [h] at e
      exact extract u 27 81 (728+1871*u) (37*((1653+4096*u)/81)) (by decide) (by omega)
  · intro e
    rcases e with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
    · left
      rw [show 1653+4096*(6+9*t)=3+9*(2914+4096*t) by omega, Nat.add_mul_mod_self_left]
    · right; left
      rw [show 1653+4096*(11+27*t)=26+27*(1729+4096*t) by omega, Nat.add_mul_mod_self_left]
    · right; right
      rw [show 1653+4096*(27+81*t)=60+81*(1385+4096*t) by omega, Nat.add_mul_mod_self_left]

def tags := (List.range 64).filter (fun s => decide (s%4 ≠ 0))
theorem count : tags.length=48 ∧ tags.Nodup := by decide +kernel

def Central (u : Nat) : Prop := ∃ s ∈ tags, D u % 32768 = 512*s

theorem exactTags (u : Nat) :
    Central u ↔ D u % 512 = 0 ∧ D u % 2048 ≠ 0 := by
  unfold Central tags
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨s,⟨_,hs⟩,e⟩
    omega
  · rintro ⟨h,z⟩
    exact ⟨(D u % 32768)/512, ⟨by omega,by omega⟩,by omega⟩

def Cut48 (i : Nat) : Prop := ∃ u, Tri u ∧ Central u ∧ i=origin u
def FullTri (i : Nat) : Prop := ∃ u, Tri u ∧ i=origin u

theorem separate (i : Nat) (p : Cut48 i) : ¬ NineCRT.Cut i := by
  obtain ⟨u,_,h,rfl⟩ := p
  rintro ⟨v,hb,_,h'⟩
  have e : v=u := by unfold origin idx at h'; omega
  subst v
  have nd := ((exactTags u).mp h).2
  unfold NineCRT.Bin at hb
  rcases hb with b|b|b|b|b|b|b|b|b <;> omega

#print axioms exactTri
#print axioms count
#print axioms exactTags
#print axioms separate
end CentralDomain
