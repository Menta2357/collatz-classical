import Golden149Comp2957
import MER262Inverse
import MER262Parameters
namespace MER262
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 650000
set_option maxRecDepth 32768
set_option exponentiation.threshold 8192

structure Point where
  x : Nat
  u : Nat
  high : 2^400≤u
  E : 9*x+7=2^180*u
  tri : x%27=15

namespace Point
variable (z : Point)

theorem large : 2^580 ≤ z.x*9+7 := by
  rw [Nat.mul_comm z.x 9,z.E,show 580=180+400 by decide,Nat.pow_add]
  exact Nat.mul_le_mul_left _ z.high

theorem dy : 2^28 ∣ 9*z.x+7 := by
  rw [z.E]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (by decide : 28≤180)) _

theorem phase : z.x%2048=1137 := K2Admit1137.phase z.x z.dy

theorem live : LiveNow z.x := by
  have H := z.tri
  exact K2Admit1137.live _ z.dy (by omega) (by omega)

theorem xStep (s : Nat) (hs : s≤179) :
    orbit (X z.x) (s+1)=2^(179-s)*z.u := by
  have first := K2Fresh108.firstStep z.x (2^179*z.u) (by
    rw [←Nat.mul_assoc,←Nat.pow_succ']
    exact z.E)
  have f : 2^179*z.u=2^s*(2^(179-s)*z.u) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le hs]
  rw [Nat.add_comm s 1,orbit_add,first,f,NexoMersenneTwoBlockBooks.evenRun]

theorem yStep (s : Nat) (hs : s≤180) :
    orbit (Y z.x) s+1=3^s*(2^(180-s)*(3*z.u)) := by
  apply R107Adaptive.oddRun
  calc
    Y z.x+1 = 3*(9*z.x+7) := by unfold Y; ring
    _ = 2^s*(2^(180-s)*(3*z.u)) := by
      rw [z.E,←Nat.mul_assoc (2^s),←Nat.pow_add,Nat.add_sub_of_le hs]
      ring

theorem xSmall (l : Nat) (hl : l≤360) : orbit (X z.x) l ≤ 9*z.x+7 := by
  by_cases early : l≤180
  · cases l with
    | zero => simp only [orbit,X]; omega
    | succ r =>
      rw [z.xStep r (by omega),z.E]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (by omega : 180≤l)
  have F : orbit (X z.x) 180=z.u := by
    simpa using z.xStep 179 (by decide)
  rw [hd,orbit_add,F,z.E]
  have A := tail180 z.u d (by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one] at A
  have H := z.high
  omega

theorem noMeet (l k : Nat) (hl : l≤360) (hk : k≤360) :
    orbit (X z.x) l ≠ orbit (Y z.x) k := by
  by_cases early : k≤180
  · apply Nat.ne_of_lt
    refine Nat.lt_of_le_of_lt (z.xSmall l hl) (K2Fresh108.upperAux _ _ ?_)
    have F : Y z.x+1=2^k*(2^(180-k)*(3*z.u)) := by
      have E : Y z.x+1=3*(9*z.x+7) := by unfold Y; ring
      rw [E,z.E,←Nat.mul_assoc (2^k),←Nat.pow_add,Nat.add_sub_of_le early]
      ring
    rw [F,z.yStep k early]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (2:Nat)≤3) k)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : 180≤k)
  have G : orbit (Y z.x) 180+1=3^181*z.u := by
    rw [z.yStep 180 (by decide)]
    change 3^180*(1*(3*z.u))=3^(180+1)*z.u
    rw [Nat.one_mul,←Nat.mul_assoc,←Nat.pow_succ]
  rw [hr,orbit_add]
  by_cases small : l≤180
  · intro hit
    cases l with
    | zero =>
      apply earlyLate z.u _ r 180 3 1 z.high G (by omega) (by decide) (by decide)
      rw [←hit,orbit,X,←z.E]
      ring
    | succ s =>
      apply earlyLate z.u _ r (179-s) 1 0 z.high G (by omega) (by decide) (by decide)
      rw [←hit,z.xStep s (by omega),Nat.one_mul,Nat.add_zero]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (by omega : 180≤l)
  have F : orbit (X z.x) 180=z.u := by simpa using z.xStep 179 (by decide)
  rw [hd,orbit_add,F]
  exact lateLate _ _ _ _ z.high G (by omega) (by omega)

theorem noCut : ¬R370OddTernaryInverseActive.Cut z.x := by
  rintro ⟨p,⟨g,_,hx,hy⟩,v,e⟩
  let k := (NexoOddTernaryInverseRouter.K p).at v
  have B := NexoOddTernaryNoCut.sourceEq p v g
  have M := Phase85Unweighted.meet_sound _ _ _ _ hx v
  have N := Phase85Unweighted.meet_sound _ _ _ _ hy v
  rw [xp_at,xp_at,←e] at M
  rw [yp_at,yp_at,←e] at N
  rw [←e] at B
  change 3^p.q*k+p.c=2^p.m*z.x at B
  change orbit (X z.x) 4 = orbit (3*k+2) (4+p.m) at M
  change orbit (27*k+20) (p.y+p.m) = orbit (Y z.x) p.y at N
  obtain ⟨_,_,_,_,_,hq,hq',_,hm',rate,_,hc',_,_,_,hy'⟩ := g
  have kh : 2^60≤k := by
    have H := z.large
    have L := Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide : 0<(3:Nat)) hq')
    have A := Nat.mul_le_mul_right z.x (show 1≤(2:Nat)^p.m from Nat.pow_pos (by decide))
    rw [Nat.one_mul] at A
    omega
  apply inverseImpossible k p.q p.m p.c p.y (2^p.m*(9*z.x+7)) kh hq hq' hm' hc' rate hy'
  · calc
      _ = 9*(2^p.m*z.x)+7*2^p.m := by ring
      _ = _ := by rw [←B]; ring
  · rw [←M,z.xStep 3 (by decide),z.E,Nat.pow_add]
    change 2^4*2^p.m*(2^176*z.u)=2^p.m*(2^180*z.u)
    ring
  · rw [←Nat.mul_assoc (3^p.y) 3, N,z.yStep p.y (by omega),z.E]
    have b : 2^p.y*2^(180-p.y)=2^180 := by
      rw [←Nat.pow_add,Nat.add_sub_of_le (by omega : p.y≤180)]
    rw [Nat.pow_add,←b]
    ring

theorem noOdd : ¬R370OddTernaryInverseActive.Updated z.x :=
  fun hit => hit.elim (K2M52.noPrior ⟨z.x,z.phase,z.tri⟩) z.noCut

-- Adaptación de los filtros de K2M52Net a un Point arbitrario de MER262.
theorem noMid : ¬R370MidHeightRouterActive.Cut z.x := by
  rintro ⟨p,g,v,h⟩
  have E : (4*z.x+3)%27=9 := by have H := z.tri; omega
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
  change (4*((B-3)/4+54*3^(p.r+1)*2^p.b*v)+3)%27=9 at E
  rw [Nat.mul_add,Nat.add_right_comm,identity,Nat.add_mod,Nat.mod_eq_zero_of_dvd D,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right S 4)] at E
  exact (by decide : ¬((0+0)%27=9)) E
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
    exact (by decide : ¬(396415%27=15)) t
  · have base : (2:Nat)^5335*K2Period.r%27=16 := by decide +kernel
    have step : (2:Nat)^5335*K2Period.M%27=0 := by decide +kernel
    have H : (9*z.x+7)%27=16 := by
      rw [e,NexoOrigin133.u,Nat.mul_add,←Nat.mul_assoc ((2:Nat)^5335) K2Period.M a,
          Nat.add_mod,base,Nat.mul_mod _ a,step]
      simp
    rw [Nat.add_mod,Nat.mul_mod,t] at H
    exact (by decide : ¬(((9%27*15)%27+7%27)%27=16)) H

theorem off : ¬GGComp2957.Updated z.x := by
  have d : 8 ∣ 9*z.x+7 := dvd_trans (by decide : 8 ∣ (2:Nat)^28) z.dy
  rintro ((((old|eq)|⟨m,_,t,_,e⟩)|⟨m,_,t,_,e⟩)|⟨m,_,t,_,e⟩)
  · exact z.off140 old
  · have A := z.large
    rw [eq] at A
    exact (by decide +kernel : ¬(2^580 ≤ K2M52Net.i*9+7)) A
  · rw [e] at d
    have A := K2GoldenHeight.residue m t
    rw [Nat.mod_eq_zero_of_dvd d] at A
    contradiction
  · rw [e] at d
    exact GGComp85.offLater m t d
  · rw [e] at d
    exact GGComp2957.offLater m t d
end Point


theorem residual (x : Nat) (big : 2^580≤x) (dy : 2^180 ∣ 9*x+7) (tr : x%27=15) :
    LiveNow x ∧ ¬GGComp2957.Updated x := by
  obtain ⟨u,E⟩ := dy
  have high : 2^400 ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<(2:Nat)^180)
    rw [←Nat.pow_add,←E]
    have h : x≤9*x+7 := by
      exact (Nat.le_mul_of_pos_left x (by decide : 0<9)).trans (Nat.le_add_right _ _)
    exact big.trans h
  let z : Point := ⟨x,u,high,E,tr⟩
  exact ⟨z.live,z.off⟩

theorem iFresh (r : Nat) : LiveNow (i r) ∧ ¬GGComp2957.Updated (i r) := by
  obtain ⟨a,b,c⟩ := iFacts r
  exact residual _ a b (by rw [←Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 81),c])

theorem jFresh (r : Nat) : LiveNow (j r) ∧ ¬GGComp2957.Updated (j r) := by
  obtain ⟨a,b,c⟩ := jFacts r
  exact residual _ a b (by rw [←Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 81),c])

theorem simultaneous (r : Nat) :
    (LiveNow (i r) ∧ ¬GGComp2957.Updated (i r)) ∧
    (LiveNow (j r) ∧ ¬GGComp2957.Updated (j r)) :=
  ⟨iFresh r,jFresh r⟩

end MER262

