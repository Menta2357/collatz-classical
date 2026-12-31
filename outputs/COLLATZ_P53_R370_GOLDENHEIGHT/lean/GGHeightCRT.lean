import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
namespace GGHeight
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem lin (N a b : Nat) (pos : 0<N) (co : Nat.Coprime N a) :
    Function.Bijective (fun x : Fin N => (⟨(b+a*x.val)%N,Nat.mod_lt _ pos⟩ : Fin N)) := by
  haveI : Finite (Fin N) := Finite.intro (Equiv.refl _)
  suffices h : Function.Injective (fun x : Fin N => (⟨(b+a*x.val)%N,Nat.mod_lt _ pos⟩ : Fin N)) from
    ⟨h,Finite.injective_iff_surjective.mp h⟩
  intro x y he
  have e : Nat.ModEq N (b+a*x.val) (b+a*y.val) := congrArg Fin.val he
  have g : Nat.ModEq N x.val y.val := Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_left_cancel' _ e)
  exact Fin.ext (g.eq_of_lt_of_lt x.isLt y.isLt)

private theorem solve (N a b y : Nat) (hy : y<N) (co : Nat.Coprime N a) :
    ∃ x : Nat, x<N ∧ (b+a*x)%N=y := by
  obtain ⟨x,hx⟩ := (lin N a b (by omega) co).2 ⟨y,hy⟩
  exact ⟨x.val,x.isLt,congrArg Fin.val hx⟩

def Raw (m s : Nat) := ∃ u : Nat, 3524+6561*s=2^m*u ∧ (3^m*u)%256=129
def idx (s : Nat) := 2197+4096*s

theorem crt (m : Nat) : ∃ s₀ : Nat, s₀<2^(m+8) ∧
    ∀ s, Raw m s ↔ s%2^(m+8)=s₀ := by
  have c : Nat.Coprime 256 (3^m) := (by decide : Nat.Coprime 256 3).pow_right _
  obtain ⟨v,hv,he⟩ := solve 256 (3^m) 0 129 (by decide) c
  rw [Nat.zero_add] at he
  have c' : Nat.Coprime (2^(m+8)) 6561 := (by decide : Nat.Coprime 2 6561).pow_left _
  have lt : 2^m*v < 2^(m+8) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left hv (Nat.pow_pos (by decide))
  obtain ⟨a,ha,ea⟩ := solve (2^(m+8)) 6561 3524 (2^m*v) lt c'
  refine ⟨a,ha,fun s => ⟨?_,?_⟩⟩
  · rintro ⟨u,eu,hu⟩
    have e : Nat.ModEq 256 u v := Nat.ModEq.cancel_left_of_coprime c (hu.trans he.symm)
    have f : Nat.ModEq (2^(m+8)) (3524+6561*s) (3524+6561*a) := by
      unfold Nat.ModEq
      rw [eu,ea]
      exact Eq.trans (show Nat.ModEq (2^(m+8)) (2^m*u) (2^m*v) by rw [Nat.pow_add]; exact e.mul_left' (2^m)) (Nat.mod_eq_of_lt lt)
    have g : Nat.ModEq (2^(m+8)) s a := Nat.ModEq.cancel_left_of_coprime c' (Nat.ModEq.add_left_cancel' _ f)
    exact Eq.trans g (Nat.mod_eq_of_lt ha)
  · intro hs
    have E : (3524+6561*s)%2^(m+8)=2^m*v := by
      have q : Nat.ModEq (2^(m+8)) s a := hs.trans (Nat.mod_eq_of_lt ha).symm
      exact Eq.trans ((q.mul_left 6561).add_left 3524) ea
    let w := (3524+6561*s)/2^(m+8)
    refine ⟨v+256*w,?_,?_⟩
    · have h := Nat.mod_add_div (3524+6561*s) (2^(m+8))
      rw [E] at h
      rw [Nat.mul_add,←Nat.mul_assoc,show 2^m*256=2^(m+8) by rw [Nat.pow_add]]
      exact h.symm
    · rw [Nat.mul_add, Nat.mul_left_comm (3^m) 256,Nat.add_mul_mod_self_left,he]

noncomputable def seed (m : Nat) := (crt m).choose
noncomputable def S (m t : Nat) := seed m + 2^(m+8)*t
noncomputable def I (m t : Nat) := idx (S m t)
theorem raw (m t : Nat) : Raw m (S m t) :=
  ((crt m).choose_spec.2 _).mpr (by unfold S; rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (crt m).choose_spec.1)
theorem exhaustive (m s : Nat) : Raw m s ↔ ∃ t, s=S m t := by
  constructor
  · intro h
    have e := ((crt m).choose_spec.2 s).mp h
    exact ⟨s/2^(m+8),by unfold S seed; rw [←e,Nat.mod_add_div]⟩
  · rintro ⟨t,rfl⟩
    exact raw m t
theorem affine (m t : Nat) : I m t=I m 0+2^(m+20)*t := by
  unfold I idx S
  rw [show m+20=m+8+12 by omega,Nat.pow_add 2 (m+8) 12]
  ring

def Good (i : Nat) := i%3≠2 ∧ i%54≠9
def Keep (j : Fin 27) : Prop := j.val%3≠2 ∧ j.val≠9
instance (j : Fin 27) : Decidable (Keep j) := by unfold Keep; infer_instance
def Allowed := Finset.univ.filter Keep
noncomputable def phase (m : Nat) (r : Fin 27) : Fin 27 :=
  ⟨(I m 0+2^(m+20)*r.val)%27, Nat.mod_lt _ (by decide)⟩
theorem phaseBij (m : Nat) : Function.Bijective (phase m) :=
  lin 27 _ _ (by decide) ((by decide : Nat.Coprime 27 2).pow_right _)
noncomputable def classes (m : Nat) := Finset.univ.filter (fun r : Fin 27 => Keep (phase m r))
theorem count (m : Nat) : (classes m).card=17 := by
  have H : Allowed.card=17 := by decide +kernel
  rw [←H]
  apply Finset.card_bij (fun r _ => phase m r)
  · intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hr).2⟩
  · intro r _ s _ e
    exact (phaseBij m).1 e
  · intro j hj
    obtain ⟨r,rfl⟩ := (phaseBij m).2 j
    exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩,rfl⟩

def cls (t : Nat) : Fin 27 := ⟨t%27,Nat.mod_lt _ (by decide)⟩
theorem classify (m t : Nat) : Good (I m t) ↔ cls t ∈ classes m := by
  have o : I m t%2=1 := by unfold I idx; omega
  have E : (phase m (cls t)).val=I m t%27 := by
    change (I m 0+2^(m+20)*(t%27))%27=_
    rw [affine m t,Nat.add_mod,Nat.mul_mod_mod,←Nat.add_mod]
  unfold classes
  rw [Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  unfold Keep Good
  rw [E,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27)]
  omega
end GGHeight
