import CollatzResidualBase0Rank0A1563H4

/-! A direct enlargement of the H4 progression via the 205 source.
The two transfers are obtained outside the entire 1563 row.
The signed changes in the three first-hit clocks are -31, +20 and +11. -/
namespace A1563Cut36

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open A1563Clock (Reserve Hit Live First first_meeting)
open A11OrderedRestoration (JointHit)
open A797Prelude (Phase797)
open CollatzResidualBase0Rank0A111431 (Outside)

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def a (t : Nat) := 45353317915+68719476736*t
def u (t : Nat) := 24546130477+37192366944*t
def v (t : Nat) := 435883474939+660451885056*t
def left (t : Nat) := 82843190363+125524238436*t
def middle (t : Nat) := 662745522899+1004193907488*t
def right (t : Nat) := 103437191807+156728328192*t

theorem price (t : Nat) :
    a t=45353317915+2^36*t ∧ 0 < u t ∧ u t < a t ∧ a t < v t ∧
    2 < left t ∧ 2 < middle t ∧ 2 < right t ∧ a t < right t := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [a,u,v,left,middle,right] <;> omega

theorem ax (t : Nat) :
    Path (X (a t)) 34 (left t) 21 244086172151 "OOEEOOOOEEOEOEEEEOOOOOOOOOOOEEOOEE" := by
  have p : Path 136059953747 34 82843190363 21 244086172151 "OOEEOOOOEEOEOEEEEOOOOOOOOOOOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (a t)=136059953747+206158430208*t by unfold X a; omega]
  exact liftAffine (z:=12) p (by decide) (by decide) t

theorem ux (t : Nat) :
    Path (X (u t)) 3 (left t) 2 7 "OEO" := by
  have p : Path 73638391433 3 82843190363 2 7 "OEO" := by
    unfold Path
    decide +kernel
  rw [show X (u t)=73638391433+111577100832*t by unfold X u; omega]
  exact liftAffine (z:=13947137604) p (by decide) (by decide) t

theorem uy (t : Nat) :
    Path (Y (u t)) 0 (middle t) 0 0 "" := by
  have p : Path 662745522899 0 662745522899 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (u t)=662745522899+1004193907488*t by unfold Y u; omega]
  exact liftAffine (z:=1004193907488) p (by decide) (by decide) t

theorem vx (t : Nat) :
    Path (X (v t)) 20 (middle t) 12 3107645 "OOEEOEOOEOOEOOEOOOEE" := by
  have p : Path 1307650424819 20 662745522899 12 3107645 "OOEEOEOOEOOEOOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (v t)=1307650424819+1981355655168*t by unfold X v; omega]
  exact liftAffine (z:=1889568) p (by decide) (by decide) t

theorem vy (t : Nat) :
    Path (Y (v t)) 10 (right t) 2 11 "OEEOEEEEEE" := by
  have p : Path 11768853823373 10 103437191807 2 11 "OEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (v t)=11768853823373+17832200896512*t by unfold Y v; omega]
  exact liftAffine (z:=17414258688) p (by decide) (by decide) t

theorem ay (t : Nat) :
    Path (Y (a t)) 21 (right t) 11 34301089 "OEEOEOOEEEEEEEOOOOOOO" := by
  have p : Path 1224539583725 21 103437191807 11 34301089 "OEEOEOOEEEEEEEOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (a t)=1224539583725+1855425871872*t by unfold Y a; omega]
  exact liftAffine (z:=884736) p (by decide) (by decide) t

theorem meetings (t : Nat) :
    orbit (X (a t)) 34 = orbit (X (u t)) 3 ∧
    orbit (Y (u t)) 0 = orbit (X (v t)) 20 ∧
    orbit (Y (v t)) 10 = orbit (Y (a t)) 21 :=
  ⟨(ax t).1.trans (ux t).1.symm,(uy t).1.trans (vx t).1.symm,
    (vy t).1.trans (ay t).1.symm⟩

theorem clocks (t : Nat) :
    (∀ n, First (X (a t)) n → ∃ k, First (X (u t)) k ∧ n=k+31) ∧
    (∀ n, First (Y (u t)) n → ∃ k, First (X (v t)) k ∧ k=n+20) ∧
    (∀ n, First (Y (v t)) n → ∃ k, First (Y (a t)) k ∧ k=n+11) := by
  obtain ⟨l,m,r⟩ := meetings t
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨k,hk,h⟩ := first_meeting hn l (by rw [(ax t).1]; unfold left; omega)
    exact ⟨k,hk,by omega⟩
  · intro n hn
    obtain ⟨k,hk,h⟩ := first_meeting hn m (by rw [(uy t).1]; unfold middle; omega)
    exact ⟨k,hk,by omega⟩
  · intro n hn
    obtain ⟨k,hk,h⟩ := first_meeting hn r (by rw [(vy t).1]; unfold right; omega)
    exact ⟨k,hk,by omega⟩

def Mask (i : Nat) : Prop :=
  (i%32=13 ∧ i%54=43 ∧ i%3=1) ∨ (i%8192=8187 ∧ i%54=31)

theorem masks (t : Nat) : Mask (u t) ∧ Mask (v t) := by
  refine ⟨Or.inl ?_,Or.inr ?_⟩ <;> simp only [u,v] <;> omega

/-- Only the 205 bridge is reused. Its input is proved from Reserve. -/
theorem source205 (E : Reserve) (s : Nat) : Transfer (Base0A11Cut205.a s) := by
  apply Base0A11Cut205.transferViaB
  apply A1563Clock.free_transfer E
  left
  unfold Base0A11Cut205.b
  omega

theorem eligible (i : Nat) (m : Mask i) : Eligible0 i ∧ i%2048≠1563 := by
  unfold Mask at m
  refine ⟨⟨?_,?_,?_⟩,by omega⟩
  · rintro ⟨s,e⟩; omega
  · rintro ⟨s,e⟩; omega
  · rintro (⟨c,k,d,e,_,_⟩ | ⟨c,k,d,e,guard,_⟩)
    · omega
    · rw [Nat.mul_assoc] at guard
      omega

/-- Use only the exterior that excludes all of row 1563. -/
theorem pointwise (E : Reserve) (i : Nat) (m : Mask i) : Transfer i := by
  by_cases q : i%256=205
  · obtain ⟨s,rfl⟩ := (Base0A11Cut205.support_iff i).mpr q
    exact source205 E s
  have el := (eligible i m).1
  unfold Mask at m
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed i
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have no58 : ¬ Base0Corte58Q12.Removed58 i := by
    intro hit
    have := Base0Corte58Q12.removed58Phase hit
    omega
  have prior := A7971387.priorNo54 i (by omega) el (by omega) direct
    (by omega) (by omega) (by omega) no58
  apply E i prior fav (by omega) (by omega) (by omega)
  · intro h
    have := A1563R38.support h
    omega
  · rintro ((hit | h797) | h1563)
    · rcases hit with h | rows
      · have := CollatzResidualBase0Rank0A111431.support h
        omega
      · unfold A11OrderedRestoration.Rows A11OrderedRestoration.Row1917
          A11OrderedRestoration.Row1387 at rows
        omega
    · unfold Phase797 at h797
      omega
    · omega

theorem transport (t : Nat) (hu : Transfer (u t)) (hv : Transfer (v t)) :
    Transfer (a t) := by
  obtain ⟨l,m,r⟩ := meetings t
  intro hx
  have h := (converges_shift _ 34).mpr hx
  rw [l] at h
  have y := hu ((converges_shift _ 3).mp h)
  have x := (converges_shift _ 0).mpr y
  rw [m] at x
  have last := (converges_shift _ 10).mpr (hv ((converges_shift _ 20).mp x))
  rw [r] at last
  exact (converges_shift _ 21).mp last

theorem transferFamily (E : Reserve) (t : Nat) : Transfer (a t) :=
  transport t (pointwise E _ (masks t).1) (pointwise E _ (masks t).2)

theorem includes38 (t : Nat) :
    114072794651+2^38*t = a (1+4*t) := by
  unfold a
  simp only [Nat.reducePow]
  omega

theorem includes45 (s : Nat) : A1563H4.a s = a (325+512*s) := by
  unfold A1563H4.a a
  omega

def Family (i : Nat) : Prop := ∃ t, i=a t

theorem support {i : Nat} (h : Family i) : i%2048=1563 := by
  obtain ⟨t,rfl⟩ := h
  unfold a
  omega

theorem away47 {i : Nat} (h : Family i) : ¬A1563Cut47.Row i := by
  obtain ⟨t,rfl⟩ := h
  rintro ⟨s,e⟩
  have q := congrArg (fun x => x%(2^36)) e
  have f (base d y : Nat) (hd : d%(2^36)=0) :
      (base+d*y)%(2^36) = base%(2^36) := by
    rw [Nat.add_mod,Nat.mul_mod,hd,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  change (45353317915+68719476736*t)%(2^36) =
      (1358689062181189147+4611686018427387904*s)%(2^36) at q
  rw [f _ _ t (by decide),f _ _ s (by decide)] at q
  contradiction

theorem includesFamily {i : Nat} (h : A1563H4.Family i) : Family i := by
  obtain ⟨s,rfl⟩ := h
  exact ⟨_,includes45 s⟩

def LocalExterior : Prop :=
  Outside (fun i => (JointHit i ∨ Phase797 i) ∨
    ((Hit i ∨ A1563Cut47.Row i) ∨ A1563H4.Family i) ∨ Family i)

theorem reserve_of_local (rem : LocalExterior) : Reserve := by
  refine A11OrderedRestoration.restrictOutside ?_ rem
  intro i h
  rcases h with old | ((hit | r) | h4) | f
  · exact Or.inl old
  · exact Or.inr (A1563Clock.support hit)
  · exact Or.inr (A1563Cut47.support r)
  · exact Or.inr (A1563H4.support h4)
  · exact Or.inr (support f)

theorem restore (rem : LocalExterior) : A1563H4.LocalExterior := by
  intro i prior nf n443 n205 n343 n38 notOld
  by_cases row : Family i
  · obtain ⟨t,rfl⟩ := row
    exact transferFamily (reserve_of_local rem) t
  · exact rem i prior nf n443 n205 n343 n38 (by
      rintro (old | hit | new)
      · exact notOld (Or.inl old)
      · exact notOld (Or.inr hit)
      · exact row new)

theorem local_iff : A1563H4.LocalExterior ↔ LocalExterior :=
  ⟨A11OrderedRestoration.restrictOutside
    (fun _ h => h.elim Or.inl (fun hit => Or.inr (Or.inl hit))),restore⟩

theorem convergence_iff_local :
    (∀ n : Nat, 0<n → Converges n) ↔ LocalExterior :=
  CollatzResidualBase0Rank0A1563H4.convergence_iff_remaining.trans local_iff

private theorem bank_phase {i s : Nat} (hi : i%8192=5659)
    (b : A11Favorable.Bank i s) : (s+1)%4=1 := by
  cases b <;> unfold A11Favorable.a at hi <;> omega

private theorem noPrefix {i s : Nat} {b : Bool} (hr : i%2048=1563)
    (p : Base0Direct27.Prefix i s b) : False := by
  cases p <;> omega

private theorem liveAt {i : Nat} (hi : i%8192=5659) (ter : i%3≠2) (no9 : i%54≠9)
    (r38 : ¬A1563R38.Hit i) : Live i := by
  have hr : i%2048=1563 := by omega
  have eligible : Eligible0 i := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨u,e⟩; omega
    · rintro ⟨u,e⟩; omega
    · rintro (⟨c,k,d,e,_,_⟩ | ⟨c,k,d,e,_,_⟩) <;> omega
  have direct : ¬Base0Direct27.Direct i := by
    rintro ⟨_,_,_,_,p,_,_,_⟩
    exact noPrefix hr p
  have no58 : ¬Base0Corte58Q12.Removed58 i := by
    intro hit
    have := Base0Corte58Q12.removed58Phase hit
    omega
  have prior := A7971387.priorNo54 i (by omega) eligible (by omega)
    direct (by omega) (by omega) no9 no58
  have notFav : ¬CollatzResidualBase0Rank0A11Favorable.Removed i := by
    rintro ⟨_,_,s,h,u,row,entry,_,phase⟩
    have residue := bank_phase hi row
    cases h with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at entry phase; omega
    | succ h =>
      rw [Nat.pow_succ,Nat.mul_comm (2^h) 2,Nat.mul_assoc] at entry
      omega
  have nj : ¬ JointHit i := by
    rintro (h|h)
    · have := CollatzResidualBase0Rank0A111431.support h
      omega
    · unfold A11OrderedRestoration.Rows A11OrderedRestoration.Row1917
        A11OrderedRestoration.Row1387 at h
      omega
  exact ⟨⟨prior,notFav,by omega,by omega,by omega,r38⟩,nj,by unfold Phase797; omega⟩

def Gain (i : Nat) : Prop :=
  Live i ∧ ¬Hit i ∧ ¬A1563Cut47.Row i ∧ ¬A1563H4.Family i ∧ Family i

theorem fresh (t : Nat) (ter : a t%3≠2) (no9 : a t%54≠9)
    (small : a t < 1358689062181189147) (out45 : t%512≠325) : Gain (a t) := by
  have row : Family (a t) := ⟨t,rfl⟩
  have outside : ¬A1563H4.Family (a t) := by
    rintro ⟨s,e⟩
    rw [includes45] at e
    unfold a at e
    omega
  refine ⟨liveAt (by unfold a; omega) ter no9 ?_,
    fun h => outside (A1563H4.includesHit h),away47 row,outside,row⟩
  rintro ⟨s,e,_⟩
  unfold A1563History.seed at e
  omega

theorem fresh38 : Gain 388950701595 :=
  fresh 5 (by decide) (by decide) (by decide) (by decide)

theorem fresh205 : Gain 1076145468955 ∧ u 15%256=205 ∧
    (1076145468955 : Nat)%274877906944≠114072794651 :=
  ⟨fresh 15 (by decide) (by decide) (by decide) (by decide),by decide,by decide⟩

theorem paidWitness (E : Reserve) : Transfer 1076145468955 :=
  transferFamily E 15

end A1563Cut36

