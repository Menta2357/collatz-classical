import K2M52Active
import Golden149Height
namespace K2GoldenHeight
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open GGHeight (I cls classes)
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192
set_option maxRecDepth 32768
abbrev Prior := K2M52Active.Updated
abbrev Added := GGHeight.Added
abbrev Support := GGHeight.Support
def Updated (i : Nat) := Prior i ∨ Added i
def Remaining := Rest Updated
theorem residue (m t : Nat) : (9*I m t+7)%8=4 := by
  change (9*(2197+4096*GGHeight.S m t)+7)%8=4
  omega
theorem later (i : Nat) (h : Prior i) (off : ¬K2Golden149.Updated i) : 8 ∣ 9*i+7 := by
  rcases h with ((((old|⟨z,root⟩)|⟨t,e⟩)|⟨z,m,a,n,e,_⟩)|eq)
  · exact (off old).elim
  · unfold K2Origin112.Root at root
    rw [root]
    exact Nat.pow_dvd_pow 2 (Nat.le_trans (by decide +kernel : 3≤K2Period.m0) (Nat.le_add_right _ _))
  · rw [e]
    exact dvd_mul_of_dvd_left (by decide +kernel : 8 ∣ (2:Nat)^5336) _
  · rw [e]
    exact dvd_mul_of_dvd_left (by decide +kernel : 8 ∣ (2:Nat)^5335) _
  · rw [eq]
    exact (by decide +kernel : 8 ∣ 9*K2M52Net.i+7)
theorem prior_iff (m t : Nat) : Prior (I m t) ↔ K2Golden149.Updated (I m t) := by
  constructor
  · intro h
    by_contra off
    have b := Nat.mod_eq_zero_of_dvd (later _ h off)
    rw [residue] at b
    contradiction
  · intro p
    exact .inl (.inl (.inl (.inl p)))
theorem keep52 : Updated 500399958596721 := .inl (.inr rfl)
theorem count (m : Nat) : (classes m).card=17 := GGHeight.count m
theorem fresh_iff (m t : Nat) (hm : 366≤m) :
    (LiveNow (I m t) ∧ ¬Prior (I m t)) ↔ cls t ∈ classes m := by
  rw [prior_iff]
  exact GGHeight.fresh_iff m t hm
theorem classes_exact (i : Nat) : Added i ↔ ∃ m, 366≤m ∧ ∃ r ∈ classes m, ∃ n, i=I m (r.val+27*n) := by
  unfold Added GGHeight.Added
  simp only [GGHeight.at_height_iff]
theorem everyFresh {m : Nat} (hm : 366≤m) {r : Fin 27} (hr : r∈classes m) (n : Nat) :
    LiveNow (I m (r.val+27*n)) ∧ ¬Prior (I m (r.val+27*n)) := by
  apply (fresh_iff _ _ hm).mpr
  rw [GGHeight.clsAP]
  exact hr

theorem net (i : Nat) : Added i ↔ Support i ∧ LiveNow i ∧ ¬Prior i := by
  constructor
  · rintro ⟨m,hm,t,ht,rfl⟩
    exact ⟨⟨m,t,hm,rfl⟩,(fresh_iff m t hm).mpr ht⟩
  · rintro ⟨⟨m,t,hm,rfl⟩,h⟩
    exact ⟨m,hm,t,(fresh_iff m t hm).mp h,rfl⟩

theorem pay (i : Nat) (a : Added i) : Transfer i := by
  obtain ⟨m,hm,t,_,rfl⟩ := a
  exact GGHeight.transfer m t hm

theorem preserve_all_cuts (i : Nat) (h : Prior i) : Updated i := .inl h

theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Added i := by
  constructor
  · exact fun h => h.2.2.elim (fun p => (h.2.1 p).elim) id
  · intro h
    exact ⟨((net i).mp h).2.1,((net i).mp h).2.2,.inr h⟩

theorem residual_iff (i : Nat) :
    (LiveNow i ∧ ¬Updated i) ↔ (LiveNow i ∧ ¬Prior i) ∧ ¬Support i := by
  constructor
  · rintro ⟨li,off⟩
    have old : ¬Prior i := fun p => off (.inl p)
    exact ⟨⟨li,old⟩,fun s => off (.inr ((net i).mpr ⟨s,li,old⟩))⟩
  · rintro ⟨⟨li,old⟩,out⟩
    exact ⟨li,fun u => u.elim old (fun a => out ((net i).mp a).1)⟩

theorem restore (rem : Remaining) : K2M52Active.Remaining := by
  intro i li off
  by_cases a : Added i
  · exact pay i a
  · exact rem i li (fun u => u.elim off a)

theorem remaining_iff : K2M52Active.Remaining ↔ Remaining :=
  ⟨fun rem i li off => rem i li (fun u => off (.inl u)),restore⟩

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  K2M52Active.convergence_iff_remaining.trans remaining_iff

theorem delta_at (m t : Nat) (hm : 366≤m) :
    (LiveNow (I m t) ∧ ¬Prior (I m t) ∧ Updated (I m t)) ↔ cls t ∈ classes m := by
  constructor
  · exact fun h => (fresh_iff m t hm).mp ⟨h.1,h.2.1⟩
  · exact fun h => (exact_delta _).mpr ⟨m,hm,t,h,rfl⟩

theorem gain (m : Nat) (hm : 366≤m) : ∃ r : Fin 27, ∀ n : Nat,
    LiveNow (I m (r.val+27*n)) ∧ ¬Prior (I m (r.val+27*n)) ∧ Updated (I m (r.val+27*n)) := by
  obtain ⟨r,h⟩ := Finset.card_pos.mp (show 0<(classes m).card by rw [count]; decide)
  refine ⟨r,fun n => (delta_at _ _ hm).mpr ?_⟩
  rw [GGHeight.clsAP]
  exact h
end K2GoldenHeight
