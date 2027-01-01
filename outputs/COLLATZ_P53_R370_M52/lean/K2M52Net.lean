import K2M52
import Contact52
namespace K2M52Net
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 8192
def i : Nat := 500399958596721
theorem phase : i%2048=1137 := by decide
theorem contact : orbit (X i) 52=1 ∧ orbit (Y i) 542=1 := MCycle.contact52
theorem pay : Transfer i :=
  R370Async360.direct 542 i ⟨52,542,by decide,by decide,contact.1.trans contact.2.symm⟩
theorem tiny (d : Nat) : orbit 1 d=1 ∨ orbit 1 d=2 := by
  induction d with
  | zero => exact Or.inl rfl
  | succ d ih =>
    rw [orbit]
    rcases ih with h|h
    · rw [h]; exact Or.inr (by decide)
    · rw [h]; exact Or.inl (by decide)
theorem noMeet (l k : Nat) (_hl : l≤360) (hk : k≤360) :
    orbit (X i) l ≠ orbit (Y i) k := by
  intro eq
  have far : orbit (Y i) 412 = 37125004 := by decide +kernel
  have link : orbit (Y i) 412 = orbit 1 (l+(360-k)) := by
    calc
      _ = orbit (orbit (Y i) k) (412-k) := by rw [←orbit_add, Nat.add_sub_of_le (by omega : k≤412)]
      _ = orbit (X i) (l+(412-k)) := by rw [←eq,orbit_add]
      _ = orbit 1 (l+(360-k)) := by
        rw [show l+(412-k)=52+(l+(360-k)) by omega,orbit_add,contact.1]
  have h := tiny (l+(360-k))
  rw [←link,far] at h
  omega
theorem noMid : ¬R370MidHeightRouterActive.Cut i := by
  rintro ⟨p,g,v,h⟩
  have E : (4*i+3)%6561=873 := by decide
  rw [h] at E
  obtain ⟨hr,hr2,hu,hu2,ho,ht,hmod,_,_,_,_,_,_,_⟩ := g
  let A := 3^(p.r+1)*p.u
  let B := 3^(p.r+1)*(p.u+216*p.a)
  have a3 : 3≤A := by
    have H : 3≤(3:Nat)^(p.r+1) := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0<(3:Nat)) (by omega : 1≤p.r+1)
    have H2 := Nat.mul_le_mul_left (3^(p.r+1)) (show 1≤p.u by omega)
    simp only [Nat.mul_one] at H2
    exact Nat.le_trans H H2
  have hA4 : A%4=3 := by
    change (A-3)%8=4 at hmod
    omega
  have eB : B=A+4*(3^(p.r+1)*54*p.a) := by dsimp [A,B]; ring
  have b4 : B%4=3 := by rw [eB,Nat.add_mul_mod_self_left,hA4]

  have bge : 3≤B := by rw [eB]; omega
  have identity : 4*((B-3)/4)+3=B := by omega
  have div : 6561 ∣ 3^(p.r+1) := Nat.pow_dvd_pow 3 (show 8≤p.r+1 by omega)
  have D : 6561 ∣ B := dvd_mul_of_dvd_left div _
  have S : 6561 ∣ 54*3^(p.r+1)*2^p.b*v :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right div _) _) _
  change (4*((B-3)/4+54*3^(p.r+1)*2^p.b*v)+3)%6561=873 at E
  rw [Nat.mul_add,Nat.add_right_comm,identity,Nat.add_mod,Nat.mod_eq_zero_of_dvd D,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right S 4)] at E
  exact (by decide : ¬((0+0)%6561=873)) E
open NexoMersenneReserveComplete (seedMeet boundedBridge)
open NexoMersenneReserveClock (seed)
theorem noReserve : ¬R370ReserveShiftedSeedActive.Cut i := by
  rintro ⟨p,g,v,E⟩
  obtain ⟨hu,hV,hd,htx,hsx,hty,hsy,hx,hy⟩ := g
  let u := p.u+p.V*v
  have K := NexoReserveSlope.seedForm p v
  change (NexoReserveShiftedSeedRouter.K p).eval v=seed u at K
  have Xmeet := Pruned370.meet_sound _ _ _ _ hx v
  have Ymeet := Pruned370.meet_sound _ _ _ _ hy v
  rw [R370OrbitAdapter.orbit_eq,R370OrbitAdapter.orbit_eq,NexoReserveShiftedSeedRouter.x_eval,NexoReserveShiftedSeedRouter.x_eval,←E,K] at Xmeet
  rw [R370OrbitAdapter.orbit_eq,R370OrbitAdapter.orbit_eq,NexoReserveShiftedSeedRouter.y_eval,NexoReserveShiftedSeedRouter.y_eval,←E,K] at Ymeet
  change orbit (X i) p.tx=orbit (X (seed u)) p.sx at Xmeet
  change orbit (Y (seed u)) p.sy=orbit (Y i) p.ty at Ymeet
  obtain ⟨k,l,kh,lh,J⟩ := boundedBridge _ _ _ _ _ _ _ _ 22 (seedMeet u) Xmeet Ymeet.symm (le_total _ _)
  have mh : max 22 (max p.sx p.sy)≤133 := max_le (by decide) (max_le hsx hsy)
  exact noMeet k l (by omega) (by omega) J


theorem noBand : ¬R370O2Band85.Updated i := by
  have ph := phase
  intro h
  have r := (K2Band.trim i ⟨by omega,by omega,by omega⟩).mp h
  exact r.elim (fun p => p.elim K2M52.fresh.2 noMid) noReserve
open K2Fresh108.CofRecentFresh (kPhase)
theorem no438 : ¬K2Live438.Added i := by
  rintro ⟨t,h⟩
  have H := phase
  rw [h] at H
  change K2Delayed.I (R370Live322Sync438.V t)%2048=1137 at H
  rw [kPhase] at H
  contradiction

theorem noComposite : ¬K2Composite.Added i := by
  rintro ⟨_,_,v,r,h,_⟩
  have H := phase
  rw [h,kPhase] at H
  contradiction

theorem no142 : ¬R370Direct142.Cut i := by
  rintro ⟨r,h⟩
  have H := phase
  rw [h] at H
  unfold R370Direct142.origin R370Direct142.cylinder Prog.at at H
  rw [Nat.add_mod,Nat.mul_mod] at H
  norm_num at H


theorem no149 : ¬R370Cut149.Cut i := by
  rintro ⟨v,h,g⟩
  have E := g.1.1
  rw [←h] at E
  exact noMeet 149 149 (by decide) (by decide) E
theorem off438 : ¬K2Live438.Updated i := by
  rintro ((((((old|d)|c)|g)|asyn)|comp)|late)
  · exact noBand old
  · exact no142 d
  · exact no149 c
  · exact noMeet 160 160 (by decide) (by decide) g.2.2
  · obtain ⟨_,_,l,k,hl,hk,eq⟩ := asyn
    exact noMeet l k hl hk eq
  · exact noComposite comp
  · exact no438 late
theorem noHigh (m a : Nat) (big : 53≤m) (e : 9*i+7=2^m*a) : False := by
  have h : (2:Nat)^53 ∣ 9*i+7 := by
    rw [e]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 big) a
  exact (by decide +kernel : ¬(2:Nat)^53 ∣ 9*i+7) h
theorem fresh : LiveNow i ∧ ¬K2Delta140.Updated i := by
  refine ⟨K2M52.fresh.1,?_⟩
  rintro ((((old|gold)|⟨z,root⟩)|⟨t,h⟩)|⟨z,m,a,n,e,_⟩)
  · exact off438 old
  · exact K2Fresh108.notGolden i phase gold
  · exact noHigh (K2Period.m0+K2Period.L*z) 1
      (Nat.le_trans (by decide +kernel : 53≤K2Period.m0) (Nat.le_add_right _ _))
      (by rw [Nat.mul_one]; exact root)
  · exact noHigh 5336 _ (by decide) h
  · exact noHigh 5335 _ (by decide) e
def Next (j : Nat) := K2Delta140.Updated j ∨ j=i
theorem exact_delta (j : Nat) : (LiveNow j ∧ ¬K2Delta140.Updated j ∧ Next j) ↔ j=i := by
  constructor
  · rintro ⟨_,h,p⟩
    exact p.resolve_left h
  · intro hj
    subst j
    exact ⟨fresh.1,fresh.2,.inr rfl⟩
theorem remaining_iff : K2Delta140.Remaining ↔ Rest Next := by
  constructor
  · exact fun h j lj off => h j lj (fun old => off (.inl old))
  · intro h j lj off
    by_cases eq : j=i
    · rw [eq]; exact pay
    · exact h j lj (fun p => p.elim off eq)
end K2M52Net
