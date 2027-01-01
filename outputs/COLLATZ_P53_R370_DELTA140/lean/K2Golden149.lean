import Golden149

namespace K2Golden149
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open GG149 (I Domain)
set_option exponentiation.threshold 2048
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def classes : List Nat := [1,2,4,5,7,8,10,13,14,16,17,19,20,22,23,25,26]
theorem count : classes.Nodup ∧ classes.length=17 ∧ ∀ r ∈ classes, r<27 := by
  refine ⟨by decide, rfl, ?_⟩
  intro r hr
  have h : classes.all (fun a => decide (a<27))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem classify (t : Nat) : Domain t ↔ t%27 ∈ classes := by
  have tab : ∀ u : Fin 27, ((u.val%3=1 ∨ u.val%3=2) ∧ u.val≠11 ↔ u.val ∈ classes) := by
    decide +kernel
  have h := tab ⟨t%27,Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  rw [Nat.mod_mod_of_dvd t (by decide : 3 ∣ 27)] at h
  exact h

theorem injective {t u : Nat} (h : I t=I u) : t=u := by
  unfold GG149.I Prog.at at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < GG149.family.d) (Nat.add_left_cancel h)

theorem disjoint {r s : Nat} (hr : r∈classes) (hs : s∈classes) (n m : Nat)
    (e : I (r+27*n)=I (s+27*m)) : r=s ∧ n=m := by
  have a := count.2.2 _ hr
  have b := count.2.2 _ hs
  have c := injective e
  omega

abbrev Prior := K2Live438.Updated
def Support (i : Nat) := ∃ t, i=I t
def Added (i : Nat) := ∃ r ∈ classes, ∃ n : Nat, i=I (r+27*n)
def Updated (i : Nat) := Prior i ∨ Added i
def Remaining := Rest Updated

theorem everyFresh {r : Nat} (hr : r∈classes) (n : Nat) :
    LiveNow (I (r+27*n)) ∧ ¬Prior (I (r+27*n)) := by
  apply GG149.fresh
  apply (classify _).mpr
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (count.2.2 _ hr)]
  exact hr

theorem net (i : Nat) : Added i ↔ Support i ∧ LiveNow i ∧ ¬Prior i := by
  constructor
  · rintro ⟨r,hr,n,rfl⟩
    exact ⟨⟨_,rfl⟩,everyFresh hr n⟩
  · rintro ⟨⟨t,rfl⟩,li,off⟩
    exact ⟨t%27,(classify t).mp ((GG149.fresh_iff t).mp ⟨li,off⟩),t/27,
      congrArg I (Nat.mod_add_div t 27).symm⟩

theorem pay (i : Nat) (a : Added i) : Transfer i := by
  obtain ⟨r,_,n,rfl⟩ := a
  exact GG149.transfer _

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

theorem restore (rem : Remaining) : K2Live438.Remaining := by
  intro i li off
  by_cases a : Added i
  · exact pay i a
  · exact rem i li (fun u => u.elim off a)

theorem remaining_iff : K2Live438.Remaining ↔ Remaining :=
  ⟨fun rem i li off => rem i li (fun u => off (.inl u)),restore⟩

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  K2Live438.convergence_iff_remaining.trans remaining_iff

theorem witness : LiveNow (I 1) ∧ ¬Prior (I 1) ∧ Updated (I 1) :=
  (exact_delta _).mpr ⟨1,by decide,0,rfl⟩
end K2Golden149
