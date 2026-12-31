import K2Golden149
import GGHeightPhysical
namespace GGHeight
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem heightUnique {m n s v : Nat} (hs : Raw m s) (hv : Raw n v)
    (e : idx s=idx v) : m=n := by
  have eq : s=v := by unfold idx at e; omega
  subst v
  obtain ⟨u,h,g⟩ := hs
  obtain ⟨w,h',g'⟩ := hv
  exact Base0K1L15.uniqueOddPow m n u w (unitOdd g) (unitOdd g') (h.symm.trans h')

theorem separate {m n t u : Nat} (e : I m t=I n u) : m=n ∧ t=u := by
  have h := heightUnique (raw m t) (raw n u) e
  subst n
  rw [affine m t,affine m u] at e
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (Nat.add_left_cancel e)⟩

theorem disjoint {m n : Nat} (r s : Fin 27) (a b : Nat)
    (e : I m (r.val+27*a)=I n (s.val+27*b)) : m=n ∧ r=s ∧ a=b := by
  obtain ⟨h,E⟩ := separate e
  exact ⟨h,Fin.ext (by omega),by omega⟩

theorem off365 (m t : Nat) (hm : 366≤m) : ¬K2Golden149.Support (I m t) := by
  rintro ⟨v,hv⟩
  have R := raw m t
  unfold I at hv
  generalize S m t = s at R hv
  obtain ⟨u,eu,gu⟩ := R
  change 3524+6561*s=2^m*u at eu
  have e : 3524+6561*s=2^365*GG149.U v := by
    change idx s=GG149.I v at hv
    clear eu gu
    unfold idx GG149.I GG149.family Prog.at at hv
    unfold GG149.U
    simp only [Nat.reducePow] at hv ⊢
    omega
  have := Base0K1L15.uniqueOddPow m 365 u (GG149.U v) (unitOdd gu)
    (by clear * - v; unfold GG149.U; omega) (eu.symm.trans e)
  exact Nat.not_lt_of_ge hm (by rw [this]; decide)

theorem noEarly (m t : Nat) (hm : 366≤m) : ¬R370Async360.Meet 360 (I m t) := by
  rintro ⟨r,s,hr,hs,eq⟩
  have R := raw m t
  unfold I at eq
  generalize S m t = b at eq R
  obtain ⟨u,E,g⟩ := R
  have hx := (cuts hm E r (by omega)).1
  have hy := (cuts hm E s (by omega)).2
  change orbit (X (idx b)) r=orbit (Y (idx b)) s at eq
  rw [Nat.add_comm 15,orbit_add,eq,←orbit_add,Nat.add_comm s,hy] at hx
  clear eq E hy
  have odd := unitOdd g
  have h := Nat.eq_of_mul_eq_mul_right (show 0<u by omega) hx
  have H := Base0K1L15.uniqueOddPow _ _ _ _ (powOdd _) (powOdd _) h
  obtain rfl : r=s := by clear * - hr hs hm H; omega
  have L := Nat.eq_of_mul_eq_mul_left (show 0<2^(m-3-r) from Nat.pow_pos (by decide)) h
  rw [Nat.pow_add,Nat.pow_add] at L
  clear * - L r
  have : 0<3^r := Nat.pow_pos (by decide)
  omega

theorem residues (m t : Nat) (hm : 366≤m) (ht : Good (I m t)) :
    I m t%2048=149 ∧ (I m t%3≠2 ∧ I m t%54≠9 ∧ I m t%65536=51349) ∧ I m t%1048576=772245 := by
  obtain ⟨_,E,_⟩ := raw m t
  have h : I m t%1048576=772245 := phase20 hm E
  have r (i : Nat) (e : i%1048576=772245) : i%2048=149 ∧ i%65536=51349 := by clear * - e; omega
  exact ⟨(r _ h).1,⟨ht.1,ht.2,(r _ h).2⟩,h⟩

theorem fresh149 (m t : Nat) (hm : 366≤m) (ht : Good (I m t)) :
    LiveNow (I m t) ∧ ¬R370Cut149.Updated (I m t) := by
  obtain ⟨ph,tr,mod⟩ := residues m t hm ht
  have odd := GGOdd149.noCut (I m t) tr.2.2 tr.1
  have res : ¬R370ReserveShiftedSeedActive.Cut (I m t) :=
    fun cut => noEarly m t hm ⟨155,155,by decide,by decide,O2Reserve232.cut_meets _ cut⟩
  have off : ¬R370O2Short232.Cut (I m t) := by
    rintro ⟨v,e⟩
    rw [e,(R370O2Row232.residues v).1] at ph
    contradiction
  obtain ⟨live,old⟩ := GG149.outsideParent (I m t) (.inl ph) tr mod odd res off
  have other (v : Nat) : I m t ≠ K2LocalHistory.J v := by
    intro e
    rw [e] at ph
    clear * - ph
    unfold K2LocalHistory.J at ph
    omega
  refine ⟨live,?_⟩
  rintro ((((h|⟨v,e⟩)|⟨v,e⟩)|⟨v,e⟩)|⟨v,e,_⟩)
  · exact old h
  · rw [e,(R370O2Bits86.residues v).1] at ph
    contradiction
  · rw [e,(R370O2Band85.residues v).1] at ph
    contradiction
  · exact other _ (e.trans (R370Direct142.form v))
  · exact other _ e

theorem previous (m t : Nat) (hm : 366≤m) (ht : Good (I m t)) :
    LiveNow (I m t) ∧ ¬K2Live438.Updated (I m t) := by
  have base := (R370Async360.residual_iff _).mpr
    ⟨(R370GlobalSync160.residual_iff _).mpr
      ⟨fresh149 m t hm ht,fun eq => noEarly m t hm ⟨160,160,by decide,by decide,eq⟩⟩,noEarly m t hm⟩
  have other (v : Nat) : I m t ≠ K2Delayed.I v := by
    intro e
    have ph := (residues m t hm ht).1
    rw [e] at ph
    clear * - ph
    unfold K2Delayed.I K2Delayed.A K2Delayed.D at ph
    omega
  refine ⟨base.1,?_⟩
  rintro ((old|⟨_,_,v,_,e,_⟩)|⟨v,e⟩)
  · exact base.2 old
  · exact other _ e
  · exact other _ e

abbrev Prior := K2Golden149.Updated
def Support (i : Nat) := ∃ m t, 366≤m ∧ i=I m t
def AtHeight (m i : Nat) := ∃ t, cls t ∈ classes m ∧ i=I m t
def Added (i : Nat) := ∃ m, 366≤m ∧ AtHeight m i
def Updated (i : Nat) := Prior i ∨ Added i
def Remaining := Rest Updated

theorem fresh_iff (m t : Nat) (hm : 366≤m) :
    (LiveNow (I m t) ∧ ¬Prior (I m t)) ↔ cls t ∈ classes m := by
  rw [←classify]
  constructor
  · intro h
    exact ⟨(ShadowOrientedGetAdmissionWallV2.liveNecessary h.1).2.1, GG149.live54 h.1⟩
  · intro ht
    have h := previous m t hm ht
    exact ⟨h.1, fun e => e.elim h.2 (fun added => off365 m t hm ((K2Golden149.net _).mp added).1)⟩

theorem clsAP (r : Fin 27) (n : Nat) : cls (r.val+27*n)=r := by
  apply Fin.ext
  exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt r.isLt)

theorem at_height_iff (m i : Nat) :
    AtHeight m i ↔ ∃ r ∈ classes m, ∃ n, i=I m (r.val+27*n) := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨cls t,ht,t/27,congrArg (I m) (Nat.mod_add_div t 27).symm⟩
  · rintro ⟨r,hr,n,rfl⟩
    exact ⟨r.val+27*n,by rw [clsAP]; exact hr,rfl⟩

theorem everyFresh {m : Nat} (hm : 366≤m) {r : Fin 27} (hr : r∈classes m) (n : Nat) :
    LiveNow (I m (r.val+27*n)) ∧ ¬Prior (I m (r.val+27*n)) := by
  apply (fresh_iff _ _ hm).mpr
  rw [clsAP]
  exact hr

theorem net (i : Nat) : Added i ↔ Support i ∧ LiveNow i ∧ ¬Prior i := by
  constructor
  · rintro ⟨m,hm,t,ht,rfl⟩
    exact ⟨⟨m,t,hm,rfl⟩,(fresh_iff m t hm).mpr ht⟩
  · rintro ⟨⟨m,t,hm,rfl⟩,h⟩
    exact ⟨m,hm,t,(fresh_iff m t hm).mp h,rfl⟩

theorem pay (i : Nat) (a : Added i) : Transfer i := by
  obtain ⟨m,hm,t,_,rfl⟩ := a
  exact transfer m t hm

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

theorem restore (rem : Remaining) : K2Golden149.Remaining := by
  intro i li off
  by_cases a : Added i
  · exact pay i a
  · exact rem i li (fun u => u.elim off a)

theorem remaining_iff : K2Golden149.Remaining ↔ Remaining :=
  ⟨fun rem i li off => rem i li (fun u => off (.inl u)),restore⟩

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  K2Golden149.convergence_iff_remaining.trans remaining_iff

theorem delta_at (m t : Nat) (hm : 366≤m) :
    (LiveNow (I m t) ∧ ¬Prior (I m t) ∧ Updated (I m t)) ↔ cls t ∈ classes m := by
  constructor
  · exact fun h => (fresh_iff m t hm).mp ⟨h.1,h.2.1⟩
  · exact fun h => (exact_delta _).mpr ⟨m,hm,t,h,rfl⟩

theorem gain (m : Nat) (hm : 366≤m) : ∃ r : Fin 27, ∀ n : Nat,
    LiveNow (I m (r.val+27*n)) ∧ ¬Prior (I m (r.val+27*n)) ∧ Updated (I m (r.val+27*n)) := by
  obtain ⟨r,h⟩ := Finset.card_pos.mp (show 0<(classes m).card by rw [count]; decide)
  refine ⟨r,fun n => (delta_at _ _ hm).mpr ?_⟩
  rw [clsAP]
  exact h
end GGHeight
