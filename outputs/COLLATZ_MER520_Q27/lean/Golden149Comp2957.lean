import Golden149Comp85
namespace GGComp2957
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open GGHeight (idx cuts powOdd phase20)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

-- Exact CRT for the 2957 branch, independent of both previous guards.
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

def Raw (m s : Nat) := ∃ u : Nat, 3524+6561*s=2^m*u ∧ (3^m*u)%4096=2957


theorem crt (m : Nat) : ∃ s₀ : Nat, s₀<2^(m+12) ∧
    ∀ s, Raw m s ↔ s%2^(m+12)=s₀ := by
  have c : Nat.Coprime 4096 (3^m) := (by decide : Nat.Coprime 4096 3).pow_right _
  obtain ⟨v,hv,he⟩ := solve 4096 (3^m) 0 2957 (by decide) c
  rw [Nat.zero_add] at he
  have c' : Nat.Coprime (2^(m+12)) 6561 := (by decide : Nat.Coprime 2 6561).pow_left _
  have lt : 2^m*v < 2^(m+12) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left hv (Nat.pow_pos (by decide))
  obtain ⟨a,ha,ea⟩ := solve (2^(m+12)) 6561 3524 (2^m*v) lt c'
  refine ⟨a,ha,fun s => ⟨?_,?_⟩⟩
  · rintro ⟨u,eu,hu⟩
    have e : Nat.ModEq 4096 u v := Nat.ModEq.cancel_left_of_coprime c (hu.trans he.symm)
    have f : Nat.ModEq (2^(m+12)) (3524+6561*s) (3524+6561*a) := by
      unfold Nat.ModEq
      rw [eu,ea]
      exact Eq.trans (show Nat.ModEq (2^(m+12)) (2^m*u) (2^m*v) by rw [Nat.pow_add]; exact e.mul_left' (2^m)) (Nat.mod_eq_of_lt lt)
    have g : Nat.ModEq (2^(m+12)) s a := Nat.ModEq.cancel_left_of_coprime c' (Nat.ModEq.add_left_cancel' _ f)
    exact Eq.trans g (Nat.mod_eq_of_lt ha)
  · intro hs
    have E : (3524+6561*s)%2^(m+12)=2^m*v := by
      have q : Nat.ModEq (2^(m+12)) s a := hs.trans (Nat.mod_eq_of_lt ha).symm
      exact Eq.trans ((q.mul_left 6561).add_left 3524) ea
    let w := (3524+6561*s)/2^(m+12)
    refine ⟨v+4096*w,?_,?_⟩
    · have h := Nat.mod_add_div (3524+6561*s) (2^(m+12))
      rw [E] at h
      rw [Nat.mul_add,←Nat.mul_assoc,show 2^m*4096=2^(m+12) by rw [Nat.pow_add]]
      exact h.symm
    · rw [Nat.mul_add, Nat.mul_left_comm (3^m) 4096,Nat.add_mul_mod_self_left,he]

noncomputable def seed (m : Nat) := (crt m).choose
noncomputable def S (m t : Nat) := seed m + 2^(m+12)*t
noncomputable def I (m t : Nat) := idx (S m t)
theorem raw (m t : Nat) : Raw m (S m t) :=
  ((crt m).choose_spec.2 _).mpr (by unfold S; rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (crt m).choose_spec.1)
theorem exhaustive (m s : Nat) : Raw m s ↔ ∃ t, s=S m t := by
  constructor
  · intro h
    have e := ((crt m).choose_spec.2 s).mp h
    exact ⟨s/2^(m+12),by unfold S seed; rw [←e,Nat.mod_add_div]⟩
  · rintro ⟨t,rfl⟩
    exact raw m t
theorem affine (m t : Nat) : I m t=I m 0+2^(m+24)*t := by
  unfold I idx S
  rw [show m+24=m+12+12 by omega,Nat.pow_add 2 (m+12) 12]
  ring

def Good (i : Nat) := i%3≠2 ∧ i%54≠9
def Keep (j : Fin 27) : Prop := j.val%3≠2 ∧ j.val≠9
instance (j : Fin 27) : Decidable (Keep j) := by unfold Keep; infer_instance
def Allowed := Finset.univ.filter Keep
noncomputable def phase (m : Nat) (r : Fin 27) : Fin 27 :=
  ⟨(I m 0+2^(m+24)*r.val)%27, Nat.mod_lt _ (by decide)⟩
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
    change (I m 0+2^(m+24)*(t%27))%27=_
    rw [affine m t,Nat.add_mod,Nat.mul_mod_mod,←Nat.add_mod]
  unfold classes
  rw [Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  unfold Keep Good
  rw [E,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27)]
  omega
theorem unitOdd {m u : Nat} (h : (3^m*u)%4096=2957) : u%2=1 := by
  have E : (3^m*u)%2=1 := by omega
  rw [Nat.mul_mod,powOdd,Nat.one_mul,Nat.mod_mod] at E
  exact E

theorem physical {m s u : Nat} (hm : 366≤m) (E : 3524+6561*s=2^m*u)
    (g : (3^m*u)%4096=2957) :
    orbit (X (idx s)) (m+24)=128+243*(3^(m-2)*u/4096) ∧
    orbit (Y (idx s)) (m+24)=128+243*(3^(m-2)*u/4096) := by
  let V := 3^(m-2)*u
  have eq : 3^m*u=9*V := by
    unfold V
    rw [show 3^m=3^2*3^(m-2) by rw [←Nat.pow_add,show 2+(m-2)=m by omega],Nat.mul_assoc]; rfl
  rw [eq] at g
  have H : V%4096=2149 := by
    have q : Nat.ModEq 4096 (9*V) (9*2149) := g.trans (by decide)
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4096 9=1) q
  obtain ⟨hx,hy⟩ := cuts hm E (m-3) (by omega)
  rw [Nat.sub_self,Nat.pow_zero,Nat.one_mul,show m-3+3=m by omega,eq] at hx
  rw [Nat.sub_self,Nat.pow_zero,Nat.one_mul,show m-3+1=m-2 by omega] at hy
  change orbit _ _+1=V at hy
  have L := meet_sound ⟨19340,36864⟩ 12 ⟨128,243⟩ 0 (by decide +kernel) (V/4096)
  have R := meet_sound ⟨2148,4096⟩ 12 ⟨128,243⟩ 0 (by decide +kernel) (V/4096)
  rw [show m+24=15+(m-3)+12 by omega,orbit_add,orbit_add (Y (idx s)),
    show orbit (X (idx s)) (15+(m-3))=19340+36864*(V/4096) by omega,
    show orbit (Y (idx s)) (15+(m-3))=2148+4096*(V/4096) by omega]
  exact ⟨L,R⟩

theorem meet (m t : Nat) (hm : 366≤m) :
    orbit (X (I m t)) (m+24)=orbit (Y (I m t)) (m+24) := by
  obtain ⟨_,E,g⟩ := raw m t
  exact (physical hm E g).1.trans (physical hm E g).2.symm

theorem transfer (m t : Nat) (hm : 366≤m) : Transfer (I m t) := by
  intro hx
  have h := (converges_shift _ (m+24)).mpr hx
  rw [meet m t hm] at h
  exact (converges_shift _ _).mp h

set_option maxHeartbeats 200000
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


-- Equality of the old and new indices forces identical valuations and units.
theorem exclusive {m n s v : Nat} (h : Raw m s) (h' : GGHeight.Raw n v)
    (e : idx s=GGHeight.idx v) : False := by
  have eq : s=v := by unfold idx at e; omega
  subst v
  obtain ⟨u,eu,gu⟩ := h
  obtain ⟨w,ew,gw⟩ := h'
  have hn := Base0K1L15.uniqueOddPow m n u w (unitOdd gu) (GGHeight.unitOdd gw)
    (eu.symm.trans ew)
  subst n
  have uw := Nat.eq_of_mul_eq_mul_left (show 0<2^m from Nat.pow_pos (by decide)) (eu.symm.trans ew)
  subst w
  have z := congrArg (fun x : Nat => x%256) gu
  change (3^m*u%4096)%256=2957%256 at z
  rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 4096),gw] at z
  exact (by decide : 129 ≠ 2957%256) z

theorem offHeight (m t : Nat) : ¬GGHeight.Support (I m t) := by
  rintro ⟨n,v,_,e⟩
  exact exclusive (raw m t) (GGHeight.raw n v) e

theorem exclusive85 {m n s v : Nat} (h : Raw m s) (h' : GGComp85.Raw n v)
    (e : idx s=GGHeight.idx v) : False := by
  have eq : s=v := by unfold idx at e; omega
  subst v
  obtain ⟨u,eu,gu⟩ := h
  obtain ⟨w,ew,gw⟩ := h'
  have hn := Base0K1L15.uniqueOddPow m n u w (unitOdd gu) (GGComp85.unitOdd gw)
    (eu.symm.trans ew)
  subst n
  have uw := Nat.eq_of_mul_eq_mul_left (show 0<2^m from Nat.pow_pos (by decide)) (eu.symm.trans ew)
  subst w
  have z := congrArg (fun x : Nat => x%512) gu
  change (3^m*u%4096)%512=2957%512 at z
  rw [Nat.mod_mod_of_dvd _ (by decide : 512 ∣ 4096),gw] at z
  exact (by decide : 85 ≠ 2957%512) z

theorem off85 (m t : Nat) : ¬GGComp85.Support (I m t) := by
  rintro ⟨n,v,_,e⟩
  exact exclusive85 (raw m t) (GGComp85.raw n v) e

theorem offLater (m t : Nat) : ¬ 8 ∣ 9*I m t+7 := by
  have h (s : Nat) : ¬ 8 ∣ 9*(2197+4096*s)+7 := by omega
  exact h (S m t)

abbrev Prior := GGComp85.Updated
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

    have off : ¬K2Golden149.Updated (I m t) :=
      fun e => e.elim h.2 (fun added => off365 m t hm ((K2Golden149.net _).mp added).1)
    refine ⟨h.1,?_⟩
    rintro ((prior|old)|comp)
    · exact offLater m t (K2GoldenHeight.later _ prior off)
    · exact offHeight m t ((GGHeight.net _).mp old).1
    · exact off85 m t ((GGComp85.net _).mp comp).1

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

theorem classes_exact (i : Nat) :
    Added i ↔ ∃ m, 366≤m ∧ ∃ r ∈ classes m, ∃ n, i=I m (r.val+27*n) := by
  unfold Added
  simp only [at_height_iff]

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

theorem restore (rem : Remaining) : GGComp85.Remaining := by
  intro i li off
  by_cases a : Added i
  · exact pay i a
  · exact rem i li (fun u => u.elim off a)

theorem remaining_iff : GGComp85.Remaining ↔ Remaining :=
  ⟨fun rem i li off => rem i li (fun u => off (.inl u)),restore⟩

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  GGComp85.convergence_iff_remaining.trans remaining_iff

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
end GGComp2957
