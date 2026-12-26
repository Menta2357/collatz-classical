import J22Q3Return
namespace J22Rest28W354E199Q3
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted TerrasClock
open J22EarlyOddSource (a b)
def JointGuard (t : Nat) : Prop :=
  ∃ h u q : Nat, J22Rest28W354Reverse3.m t+1=2^h*u ∧ 3^h*u=4*q+1 ∧ J22Q3Return.GoodQ q
def Guard (z : Nat) : Prop := z%16=12 ∧ JointGuard (z/16)

theorem payEight (t : Nat)
    (ih : RankedUnion.Lower Joint1001.Candidate (1213687120788552902077437+1530046740449765049237504*t)) :
    Transfer (316010977384870800459549+398382381762377442951168*t) := by
  have P := J22Rest28RankedCore.pay 1213687120788552902077437 1530046740449765049237504
    93632882188109866802829 118039224225889612726272 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have x := shift_meet (xp ⟨316010977384870800459549,398382381762377442951168⟩) 15 (xp ⟨93632882188109866802829,118039224225889612726272⟩) 18 (by decide +kernel) t
  have y := shift_meet (yp ⟨93632882188109866802829,118039224225889612726272⟩) 18 (yp ⟨316010977384870800459549,398382381762377442951168⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  exact fun hx => y (P (x hx))

theorem payFive (t : Nat) (hg : JointGuard t) :
    Transfer (280898646564329600408505+354117672677668838178816*t) := by
  obtain ⟨h,u,q,hm,he,hq⟩ := hg
  have P : Converges (3*J22Rest28W354Reverse3.m t+2) → Converges (J22Rest28W354Reverse3.m t) := by
    exact J22Q3Return.adaptive h _ u q hm he hq
  have Hx := shift_meet (xp ⟨280898646564329600408505,354117672677668838178816⟩) 18
    ⟨21091186753561781024327,26588814358957503287787⟩ 0 (by decide +kernel) t
  have Hy := shift_meet ⟨7030395584520593674775,8862938119652501095929⟩ 0
    (yp ⟨280898646564329600408505,354117672677668838178816⟩) 18 (by decide +kernel) t
  rw [xp_at] at Hx
  rw [yp_at] at Hy
  have xx : (⟨21091186753561781024327,26588814358957503287787⟩ : Prog).at t=3*J22Rest28W354Reverse3.m t+2 := by
    dsimp [J22Rest28W354Reverse3.m,Prog.at]
    omega
  rw [xx] at Hx
  have yy : (⟨7030395584520593674775,8862938119652501095929⟩ : Prog).at t=J22Rest28W354Reverse3.m t := rfl
  rw [yy] at Hy
  exact fun hx => Hy (P (Hx hx))

theorem disjoint (t : Nat) :
    ¬(JointGuard t ∧ J22Rest28W354E199Rat18.JointGuard t) := by
  rintro ⟨⟨h,u,q,hm,he,hq⟩,⟨k,v,hv,hm2,he2⟩⟩
  have ou : u%2=1 := by
    have hh := Nat.mul_mod (3^h) u 2
    rw [he] at hh
    by_cases hz : u%2=0
    · rw [hz,Nat.mul_zero,Nat.zero_mod] at hh
      omega
    · omega
  have ov : v%2=1 := by
    have hh := Nat.mul_mod (3^k) v 2
    have hh2 : (3^k*v)%2=1 := by omega
    rw [hh2] at hh
    by_cases hz : v%2=0
    · rw [hz,Nat.mul_zero,Nat.zero_mod] at hh
      omega
    · omega
  have eq := Q167.uniqueOdd h k u v (hm.symm.trans hm2) ou ov
  obtain ⟨rfl,rfl⟩ := eq
  omega

theorem disjointReturns (t : Nat) :
    ¬(JointGuard t ∧ J22Rest28W354E199QReturn.JointGuard t) := by
  rintro ⟨⟨h,u,q,hm,he,hq⟩,⟨k,v,q2,hm2,he2,hq2⟩⟩
  have ou : u%2=1 := by
    have hh : (3^h*u)%2=1 := by rw [he]; omega
    exact Q167.oddFactor _ _ hh
  have ov : v%2=1 := by
    have hh : (3^k*v)%2=1 := by rw [he2]; omega
    exact Q167.oddFactor _ _ hh
  obtain ⟨rfl,rfl⟩ := Q167.uniqueOdd h k u v (hm.symm.trans hm2) ou ov
  have eq : q=q2 := by omega
  subst q2
  obtain ⟨s,n,d,hs,_,_⟩ := hq
  rcases hq2 with h2|h1
  · obtain ⟨r,nn,dd,hr,_,_⟩ := h2
    omega
  · obtain ⟨r,nn,dd,hr,_,_⟩ := h1
    omega

theorem payM (t : Nat) (hg : JointGuard t)
    (ih : RankedUnion.Lower Joint1001.Candidate (1213687120788552902077437+1530046740449765049237504*t)) :
    Transfer (45719180755913020899+57636339954047662464*t) := by

  have T1 := J22Rest28RankedCore.pay 1213687120788552902077437 1530046740449765049237504 4389041352567650006385 5533088635588575596544 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T2 := J22Rest28RankedCore.pay 1213687120788552902077437 1530046740449765049237504 62421921458739911201929 78692816150593075150848 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := J22Rest28RankedCore.pay 1213687120788552902077437 1530046740449765049237504 124843842917479822403851 157385632301186150301696 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T4 := J22Rest28RankedCore.pay 1213687120788552902077437 1530046740449765049237504 23408220547027466700709 29509806056472403181568 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T5 := payFive t hg
  have T6 := J22Rest28RankedCore.pay 1213687120788552902077437 1530046740449765049237504 15605480364684977800471 19673204037648268787712 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T7 := J22Rest28RankedCore.pay 1213687120788552902077437 1530046740449765049237504 140449323282164800204245 177058836338834419089408 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T8 := payEight t ih
  have T9 := J22Rest28RankedCore.pay 1213687120788552902077437 1530046740449765049237504 140449323282164800204243 177058836338834419089408 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨45719180755913020899,57636339954047662464⟩) 6 (xp ⟨4389041352567650006385,5533088635588575596544⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨4389041352567650006385,5533088635588575596544⟩) 11 (xp ⟨62421921458739911201929,78692816150593075150848⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨62421921458739911201929,78692816150593075150848⟩) 18 (xp ⟨124843842917479822403851,157385632301186150301696⟩) 19 (by decide +kernel) t
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨124843842917479822403851,157385632301186150301696⟩) 19 (xp ⟨23408220547027466700709,29509806056472403181568⟩) 15 (by decide +kernel) t
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨23408220547027466700709,29509806056472403181568⟩) 15 (xp ⟨280898646564329600408505,354117672677668838178816⟩) 17 (by decide +kernel) t
  rw [yp_at,xp_at] at H4
  have H5 := shift_meet (yp ⟨280898646564329600408505,354117672677668838178816⟩) 17 (xp ⟨15605480364684977800471,19673204037648268787712⟩) 16 (by decide +kernel) t
  rw [yp_at,xp_at] at H5
  have H6 := shift_meet (yp ⟨15605480364684977800471,19673204037648268787712⟩) 16 (xp ⟨140449323282164800204245,177058836338834419089408⟩) 16 (by decide +kernel) t
  rw [yp_at,xp_at] at H6
  have H7 := shift_meet (yp ⟨140449323282164800204245,177058836338834419089408⟩) 16 (xp ⟨316010977384870800459549,398382381762377442951168⟩) 14 (by decide +kernel) t
  rw [yp_at,xp_at] at H7
  have H8 := shift_meet (yp ⟨316010977384870800459549,398382381762377442951168⟩) 14 (xp ⟨140449323282164800204243,177058836338834419089408⟩) 16 (by decide +kernel) t
  rw [yp_at,xp_at] at H8
  have H9 := shift_meet (yp ⟨140449323282164800204243,177058836338834419089408⟩) 16 (yp ⟨45719180755913020899,57636339954047662464⟩) 6 (by decide +kernel) t
  rw [yp_at,yp_at] at H9
  exact fun hx => H9 (T9 (H8 (T8 (H7 (T7 (H6 (T6 (H5 (T5 (H4 (T4 (H3 (T3 (H2 (T2 (H1 (T1 (H0 hx))))))))))))))))))

theorem payJ (t : Nat) (hg : JointGuard t)
    (ih : RankedUnion.Lower Joint1001.Candidate (1213687120788552902077437+1530046740449765049237504*t)) :
    Transfer (91438361511826041799+115272679908095324928*t) := by
  have P := payM t hg ih
  have Hx := shift_meet (xp ⟨91438361511826041799,115272679908095324928⟩) 8 (xp ⟨45719180755913020899,57636339954047662464⟩) 7 (by decide +kernel) t
  have Hy := shift_meet (yp ⟨45719180755913020899,57636339954047662464⟩) 7 (yp ⟨91438361511826041799,115272679908095324928⟩) 8 (by decide +kernel) t
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  exact fun hx => Hy (P (Hx hx))

theorem pay (z : Nat) (hg : Guard z)
    (ih : RankedUnion.Lower Joint1001.Candidate (66152065451229115149309+95627921278110315577344*z)) :
    Transfer (94508592938752912189+136619472483668533248*z) := by
  let t := z/16
  have eq : z=12+16*t := by unfold t; have := hg.1; omega
  rw [show 66152065451229115149309+95627921278110315577344*z=1213687120788552902077437+1530046740449765049237504*t by omega] at ih
  have P := payJ t hg.2 ih
  have Hx := shift_meet (xp ⟨1733942262742775311165,2185911559738696531968⟩) 13 (xp ⟨91438361511826041799,115272679908095324928⟩) 4 (by decide +kernel) t
  have Hy := shift_meet (yp ⟨91438361511826041799,115272679908095324928⟩) 4 (yp ⟨1733942262742775311165,2185911559738696531968⟩) 13 (by decide +kernel) t
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  rw [show 94508592938752912189+136619472483668533248*z=1733942262742775311165+2185911559738696531968*t by omega]
  exact fun hx => Hy (P (Hx hx))
def Proposed (i : Nat) : Prop := ∃ t, Guard t ∧ i=a (354+512*t)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i

theorem solve (t : Nat) (hg : Guard t)
    (ih : RankedUnion.Lower Joint1001.Candidate (a (354+512*t))) :
    Transfer (a (354+512*t)) := by
  rw [show a (354+512*t)=66152065451229115149309+95627921278110315577344*t by unfold a; omega] at ih
  apply J22EarlyOddSource.route
  rw [show b (354+512*t)=875079564247712149+1264995115589523456*t by unfold b; omega]
  have T1 := J22Rest28RankedCore.pay 66152065451229115149309 95627921278110315577344 112010184223707155185 161919374795459002368 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T2 := J22Rest28RankedCore.pay 66152065451229115149309 95627921278110315577344 504045829006682198335 728637186579565510656 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := J22Rest28RankedCore.pay 66152065451229115149309 95627921278110315577344 336030552671121465555 485758124386377007104 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T4 := pay t hg ih
  have T5 := J22Rest28RankedCore.pay 66152065451229115149309 95627921278110315577344 168015276335560732779 242879062193188503552 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨875079564247712149,1264995115589523456⟩) 11 (xp ⟨112010184223707155185,161919374795459002368⟩) 18 (by decide +kernel) t
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨112010184223707155185,161919374795459002368⟩) 18 (xp ⟨504045829006682198335,728637186579565510656⟩) 17 (by decide +kernel) t
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨504045829006682198335,728637186579565510656⟩) 17 (xp ⟨336030552671121465555,485758124386377007104⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨336030552671121465555,485758124386377007104⟩) 18 (xp ⟨94508592938752912189,136619472483668533248⟩) 13 (by decide +kernel) t
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨94508592938752912189,136619472483668533248⟩) 13 (xp ⟨168015276335560732779,242879062193188503552⟩) 17 (by decide +kernel) t
  rw [yp_at,xp_at] at H4
  have H5 := shift_meet (yp ⟨168015276335560732779,242879062193188503552⟩) 17 (yp ⟨875079564247712149,1264995115589523456⟩) 11 (by decide +kernel) t
  rw [yp_at,yp_at] at H5

  exact fun hx => H5 (T5 (H4 (T4 (H3 (T3 (H2 (T2 (H1 (T1 (H0 hx))))))))))

theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨t,hg,rfl⟩ _ _ ih
  exact solve t hg ih
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  · rintro ⟨t,hg,rfl⟩
    have e : JointGate92V7Last22Guard.edge22 (188+1024*(354+512*t)) = a (354+512*t) := by
      unfold JointGate92V7Last22Guard.edge22 a
      omega
    have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*(354+512*t))
    rw [e] at live
    exact ⟨live.1,live.2,.inr ⟨t,hg,rfl⟩⟩
end J22Rest28W354E199Q3
