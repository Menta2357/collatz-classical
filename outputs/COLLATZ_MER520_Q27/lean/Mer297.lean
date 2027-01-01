import Mer297Pin
namespace Mer297
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open NexoMersenneLiveNowV3 (oldLive noGuard1107 noCut85 noAdaptive noNine)
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768
set_option exponentiation.threshold 8192
private theorem live21 (v : Nat) (ph : v%2048=1137) (tr : v%27=21) : LiveNow v := by
  have safe : P53Three.Safe v := by
    unfold P53Three.Safe
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  have avoid : ¬R107Adaptive.Added135 v := by
    rintro ⟨t,h⟩
    rw [h] at tr
    unfold R107Adaptive.index61 at tr
    rw [Nat.add_mod,Nat.mul_mod] at tr
    norm_num at tr
  have ol := oldLive (Or.inl ph) safe
  refine ⟨⟨⟨ol,avoid,by omega,by omega,?_⟩,?_,noAdaptive ph⟩,noNine ph⟩
  · unfold Phase829.Removed MultiPhase523.Block
    omega
  · rintro (h|h|h)
    · omega
    · exact noGuard1107 ph h
    · exact noCut85 ph h

def Meet (x : Nat) := ∃ l k : Nat, l≤360 ∧ k≤360 ∧ orbit (X x) l=orbit (Y x) k
structure Point where
  x : Nat
  large : 2^100 ≤ x
  phase : x%2048=1137
  tri : x%27=21
  noMeet : ∀ l k : Nat, l≤360 → k≤360 → orbit (X x) l ≠ orbit (Y x) k

namespace Point
variable (z : Point)
theorem noCut : ¬R370OddTernaryInverseActive.Cut z.x := by
  rintro ⟨p,⟨g,_,hx,_⟩,v,e⟩
  let k := (NexoOddTernaryInverseRouter.K p).at v
  have B := NexoOddTernaryNoCut.sourceEq p v g
  have M := Phase85Unweighted.meet_sound _ _ _ _ hx v
  rw [xp_at,xp_at,←e] at M
  rw [←e] at B
  change 3^p.q*k+p.c=2^p.m*z.x at B
  change orbit (X z.x) 4 = orbit (3*k+2) (4+p.m) at M
  obtain ⟨_,_,_,_,_,_,hq,hm,hm',rate,_,hc,_,_,_,_⟩ := g
  apply veto z.x k p.q p.m p.c z.large z.tri hq hm hm' hc rate B
  rw [←M]
  have ph := z.phase
  have E : z.x=1+16*(z.x/16) := by omega
  unfold X
  rw [show 3*z.x+2=5+2^4*(3*(z.x/16)) by omega,Power261.liftOrbit]
  rw [show orbit 5 4=1 by decide,show oddCount 5 4=1 by decide]
  omega

theorem noOdd : ¬R370OddTernaryInverseActive.Updated z.x :=
  fun hit => hit.elim (Mer272History.noPrior ⟨z.x,z.phase,z.tri⟩) z.noCut

-- Adaptación de los filtros de K2M52Net a un Point arbitrario de MER262.
theorem noMid : ¬R370MidHeightRouterActive.Cut z.x := by
  rintro ⟨p,g,v,h⟩
  have E : (4*z.x+3)%27=6 := by have H := z.tri; omega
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
  have div : 27 ∣ 3^(p.r+1) := Nat.pow_dvd_pow 3 (show 3≤p.r+1 by omega)
  have D : 27 ∣ B := dvd_mul_of_dvd_left div _
  have S : 27 ∣ 54*3^(p.r+1)*2^p.b*v :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right div _) _) _
  change (4*((B-3)/4+54*3^(p.r+1)*2^p.b*v)+3)%27=6 at E
  rw [Nat.mul_add,Nat.add_right_comm,identity,Nat.add_mod,Nat.mod_eq_zero_of_dvd D,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right S 4)] at E
  exact (by decide : ¬((0+0)%27=6)) E
open NexoMersenneReserveComplete (seedMeet boundedBridge)
open NexoMersenneReserveClock (seed)
theorem noReserve : ¬R370ReserveShiftedSeedActive.Cut z.x := by
  rintro ⟨p,g,v,E⟩
  obtain ⟨hu,hV,hd,htx,hsx,hty,hsy,hx,hy⟩ := g
  let u := p.u+p.V*v
  have K := NexoReserveSlope.seedForm p v
  change (NexoReserveShiftedSeedRouter.K p).eval v=seed u at K
  have Xmeet := Pruned370.meet_sound _ _ _ _ hx v
  have Ymeet := Pruned370.meet_sound _ _ _ _ hy v
  rw [R370OrbitAdapter.orbit_eq,R370OrbitAdapter.orbit_eq,NexoReserveShiftedSeedRouter.x_eval,NexoReserveShiftedSeedRouter.x_eval,←E,K] at Xmeet
  rw [R370OrbitAdapter.orbit_eq,R370OrbitAdapter.orbit_eq,NexoReserveShiftedSeedRouter.y_eval,NexoReserveShiftedSeedRouter.y_eval,←E,K] at Ymeet
  change orbit (X z.x) p.tx=orbit (X (seed u)) p.sx at Xmeet
  change orbit (Y (seed u)) p.sy=orbit (Y z.x) p.ty at Ymeet
  obtain ⟨k,l,kh,lh,J⟩ := boundedBridge _ _ _ _ _ _ _ _ 22 (seedMeet u) Xmeet Ymeet.symm (le_total _ _)
  have mh : max 22 (max p.sx p.sy)≤133 := max_le (by decide) (max_le hsx hsy)
  exact z.noMeet k l (by omega) (by omega) J


theorem noBand : ¬R370O2Band85.Updated z.x := by
  have ph := z.phase
  intro h
  have r := (K2Band.trim z.x ⟨by omega,by omega,by omega⟩).mp h
  exact r.elim (fun p => p.elim z.noOdd z.noMid) z.noReserve
open K2Fresh108.CofRecentFresh (kPhase)
theorem no438 : ¬K2Live438.Added z.x := by
  rintro ⟨t,h⟩
  have H := z.phase
  rw [h] at H
  change K2Delayed.I (R370Live322Sync438.V t)%2048=1137 at H
  rw [kPhase] at H
  contradiction

theorem noComposite : ¬K2Composite.Added z.x := by
  rintro ⟨_,_,v,r,h,_⟩
  have H := z.phase
  rw [h,kPhase] at H
  contradiction

theorem no142 : ¬R370Direct142.Cut z.x := by
  rintro ⟨r,h⟩
  have H := z.phase
  rw [h] at H
  unfold R370Direct142.origin R370Direct142.cylinder Prog.at at H
  rw [Nat.add_mod,Nat.mul_mod] at H
  norm_num at H


theorem no149 : ¬R370Cut149.Cut z.x := by
  rintro ⟨v,h,g⟩
  have E := g.1.1
  rw [←h] at E
  exact z.noMeet 149 149 (by decide) (by decide) E
theorem off438 : ¬K2Live438.Updated z.x := by
  rintro ((((((old|d)|c)|g)|asyn)|comp)|late)
  · exact z.noBand old
  · exact z.no142 d
  · exact z.no149 c
  · exact z.noMeet 160 160 (by decide) (by decide) g.2.2
  · obtain ⟨_,_,l,k,hl,hk,eq⟩ := asyn
    exact z.noMeet l k hl hk eq
  · exact z.noComposite comp
  · exact z.no438 late

theorem off140 : ¬K2Delta140.Updated z.x := by
  have t := z.tri
  rintro ((((old|gold)|⟨a,root⟩)|⟨b,h⟩)|⟨a,m,c,n,e,_⟩)
  · exact z.off438 old
  · exact K2Fresh108.notGolden z.x z.phase gold
  · have eq := (K2Reserve92.root_iff _ _).mp root
    rw [eq,NexoMersenneAdmissionScreenV2.mod27] at t
    contradiction
  · rw [K2Union120.agree] at h
    have h' := K2Fresh108.ternary z.x b h
    rw [←Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 531441),h'] at t
    exact (by decide : ¬(396415%27=21)) t
  · have base : (2:Nat)^5335*K2Period.r%27=16 := by decide +kernel
    have step : (2:Nat)^5335*K2Period.M%27=0 := by decide +kernel
    have H : (9*z.x+7)%27=16 := by
      rw [e,NexoOrigin133.u,Nat.mul_add,←Nat.mul_assoc ((2:Nat)^5335) K2Period.M a,
          Nat.add_mod,base,Nat.mul_mod _ a,step]
      simp
    rw [Nat.add_mod,Nat.mul_mod,t] at H
    exact (by decide : ¬(((9%27*21)%27+7%27)%27=16)) H

theorem off : ¬GGComp2957.Updated z.x := by
  have d : 8 ∣ 9*z.x+7 := by have ph := z.phase; omega
  rintro ((((old|eq)|⟨m,_,t,_,e⟩)|⟨m,_,t,_,e⟩)|⟨m,_,t,_,e⟩)
  · exact z.off140 old
  · have A := z.large
    rw [eq] at A
    exact (by decide +kernel : ¬(2^100 ≤ K2M52Net.i)) A
  · rw [e] at d
    have A := K2GoldenHeight.residue m t
    rw [Nat.mod_eq_zero_of_dvd d] at A
    contradiction

  · rw [e] at d
    exact GGComp85.offLater m t d
  · rw [e] at d
    exact GGComp2957.offLater m t d

theorem retained : ¬K2Mer291.Updated z.x := by
  have neq (k : Nat) : z.x ≠ Mer273.I k := by
    intro eq
    have H := z.tri
    rw [eq] at H
    have A : Mer273.I k%81=15 := (Power263.indexAP k).1
    omega
  rintro ((((old|⟨s,e⟩)|⟨k,_,e⟩)|cut)|⟨t,_,e⟩)
  · exact z.off old
  · exact neq (Power263.r s) e
  · exact neq k e
  · obtain ⟨t,e⟩ := K2Mer285.image cut
    exact neq _ e
  · exact neq _ e
end Point

theorem alternative (x : Nat) (big : 2^100≤x) (ph : x%2048=1137) (tr : x%27=21) :
    LiveNow x ∧ ((Meet x ∧ Transfer x) ∨ ¬K2Mer291.Updated x) := by
  refine ⟨live21 x ph tr, ?_⟩
  by_cases h : Meet x
  · refine Or.inl ⟨h,?_⟩
    obtain ⟨l,k,_,_,hit⟩ := h
    intro cx
    apply (converges_shift (Y x) k).mp
    rw [←hit]
    exact (converges_shift (X x) l).mpr cx
  · exact Or.inr (Point.retained ⟨x,big,ph,tr,fun l k hl hk e => h ⟨l,k,hl,hk,e⟩⟩)
end Mer297
