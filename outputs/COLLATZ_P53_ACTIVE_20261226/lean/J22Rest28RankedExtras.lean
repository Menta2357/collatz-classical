import J22Rest28RankedCore
import J22Rest28W370
import J22Rest28Crossings
import J22Rest28W468
import J22Rest28W258

namespace J22Rest28RankedExtras
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge TerrasClock GapSkewFast103 Phase85Unweighted
open J22EarlyOddSource (a b da db)
open J22Rest28W370 (w originStep sourceBase sourceStep rowCheck rowsPass)

private theorem join10 (t : Nat)
    (ht : Transfer (1271677670391104935+3794985346768570368*t)) :
    Transfer (b (w (10+32*t))) := by
  have H := shift_meet (xp ⟨13564561817505119317,40479843698864750592⟩) 13
    (xp ⟨1271677670391104935,3794985346768570368⟩) 8 (by decide +kernel) t
  have G := shift_meet (yp ⟨1271677670391104935,3794985346768570368⟩) 10
    (yp ⟨13564561817505119317,40479843698864750592⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at H
  rw [yp_at,yp_at] at G
  rw [show b (w (10+32*t)) = 13564561817505119317+40479843698864750592*t by unfold b w; omega]
  exact fun hx => G (ht (H hx))

private theorem join26 (t : Nat)
    (ht : Transfer (3169170343775390119+3794985346768570368*t)) :
    Transfer (b (w (26+32*t))) := by
  have H := shift_meet (xp ⟨33804483666937494613,40479843698864750592⟩) 13
    (xp ⟨3169170343775390119,3794985346768570368⟩) 8 (by decide +kernel) t
  have G := shift_meet (yp ⟨3169170343775390119,3794985346768570368⟩) 10
    (yp ⟨33804483666937494613,40479843698864750592⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at H
  rw [yp_at,yp_at] at G
  rw [show b (w (26+32*t)) = 33804483666937494613+40479843698864750592*t by unfold b w; omega]
  exact fun hx => G (ht (H hx))

theorem from370 (z : Nat) (rst : RankedUnion.Lower Joint1001.Candidate (a (w z))) : Transfer (a (w z)) := by
  let r := z%32
  let t := z/32
  have eq : z=r+32*t := by dsimp [r,t]; omega
  have mem : r∈List.range 32 := List.mem_range.mpr (by dsimp [r]; omega)
  have hc := List.all_eq_true.mp rowsPass _ mem
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hl, hfull⟩, hlate⟩ := hc
  have hA : a (w z) = a (w r)+originStep*t := by rw [eq]; unfold a w originStep; omega
  rw [hA] at rst
  have hb := J22Rest28RankedCore.payOriginal (a (w r)) originStep (sourceBase r) (sourceStep r) t rst hl hfull hlate
  apply J22EarlyOddSource.route
  rw [eq]
  by_cases h10 : r=10
  · rw [h10]
    exact join10 t (by simpa only [h10, sourceBase, sourceStep, if_true, true_or] using hb)
  by_cases h26 : r=26
  · rw [h26]
    exact join26 t (by simpa only [h26, sourceBase, sourceStep, show (26:Nat)≠10 by decide, if_false, if_true, false_or] using hb)
  have he : b (w (r+32*t))=b (w r)+40479843698864750592*t := by unfold b w; omega
  rw [he]
  simpa only [sourceBase, sourceStep, h10,h26, if_false,or_self] using hb



private theorem patch125 (t : Nat)
    (ht : Transfer (1865338710989796154088138919+2447661353548047009491976192*t)) : Transfer (264993399273801282605175275449+347719209667631552239673278464*t) := by
  have H := shift_meet (xp ⟨264993399273801282605175275449,347719209667631552239673278464⟩) 28 (xp ⟨1865338710989796154088138919,2447661353548047009491976192⟩) 5 (by decide +kernel) t
  have G := shift_meet (yp ⟨1865338710989796154088138919,2447661353548047009491976192⟩) 13 (yp ⟨264993399273801282605175275449,347719209667631552239673278464⟩) 36 (by decide +kernel) t
  rw [xp_at,xp_at] at H
  rw [yp_at,yp_at] at G
  exact fun hx => G (ht (H hx))

theorem from125 (z : Nat) (rst : RankedUnion.Lower Joint1001.Candidate (a (125+512*z))) : Transfer (a (125+512*z)) := by
  apply J22EarlyOddSource.route
  by_cases hit : z%274877906944=209481756892
  · have eq : z=209481756892+274877906944*(z/274877906944) := by omega
    rw [eq] at rst ⊢
    rw [show b (125+512*(209481756892+274877906944*(z/274877906944)))=264993399273801282605175275449+347719209667631552239673278464*(z/274877906944) by unfold b; omega]
    apply patch125
    rw [show a (125+512*(209481756892+274877906944*(z/274877906944)))=20032304957291800032403900737088509+26286002846332564869435637666676736*(z/274877906944) by unfold a; omega] at rst
    exact J22Rest28RankedCore.pay 20032304957291800032403900737088509 26286002846332564869435637666676736 1865338710989796154088138919 2447661353548047009491976192 (z/274877906944) rst
      (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel)) (by decide +kernel) (by decide +kernel)
  · rw [show b (125+512*z)=309290733251616697+1264995115589523456*z by unfold b; omega]
    rw [show a (125+512*z)=23380983473324306033661+95627921278110315577344*z by unfold a; omega] at rst
    exact J22Rest28RankedCore.pay 23380983473324306033661 95627921278110315577344 309290733251616697 1264995115589523456 z rst
      (by decide +kernel) (J22ExteriorCRT125363.outside125 z hit) (by decide +kernel) (by decide +kernel)

private theorem patch363 (t : Nat)
    (ht : Transfer (143816409426250036252027047+2447661353548047009491976192*t)) : Transfer (20430819872382537623059562401+347719209667631552239673278464*t) := by
  have H := shift_meet (xp ⟨20430819872382537623059562401,347719209667631552239673278464⟩) 28 (xp ⟨143816409426250036252027047,2447661353548047009491976192⟩) 5 (by decide +kernel) t
  have G := shift_meet (yp ⟨143816409426250036252027047,2447661353548047009491976192⟩) 13 (yp ⟨20430819872382537623059562401,347719209667631552239673278464⟩) 36 (by decide +kernel) t
  rw [xp_at,xp_at] at H
  rw [yp_at,yp_at] at G
  exact fun hx => G (ht (H hx))

theorem from363 (z : Nat) (rst : RankedUnion.Lower Joint1001.Candidate (a (363+512*z))) : Transfer (a (363+512*z)) := by
  apply J22EarlyOddSource.route
  by_cases hit : z%274877906944=16150908110
  · have eq : z=16150908110+274877906944*(z/274877906944) := by omega
    rw [eq] at rst ⊢
    rw [show b (363+512*(16150908110+274877906944*(z/274877906944)))=20430819872382537623059562401+347719209667631552239673278464*(z/274877906944) by unfold b; omega]
    apply patch363
    rw [show a (363+512*(16150908110+274877906944*(z/274877906944)))=1544477769380906486337730439900157+26286002846332564869435637666676736*(z/274877906944) by unfold a; omega] at rst
    exact J22Rest28RankedCore.pay 1544477769380906486337730439900157 26286002846332564869435637666676736 143816409426250036252027047 2447661353548047009491976192 (z/274877906944) rst
      (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel)) (by decide +kernel) (by decide +kernel)
  · rw [show b (363+512*z)=897315806513934241+1264995115589523456*z by unfold b; omega]
    rw [show a (363+512*z)=67833025004945898040317+95627921278110315577344*z by unfold a; omega] at rst
    exact J22Rest28RankedCore.pay 67833025004945898040317 95627921278110315577344 897315806513934241 1264995115589523456 z rst
      (by decide +kernel) (J22ExteriorCRT125363.outside363 z hit) (by decide +kernel) (by decide +kernel)



private theorem patch468 (t : Nat)
    (ht : Transfer (786361105170729879237651453+3056125866219417939606503424*t)) : Transfer (22367604769300761009426529837+86929802416907888059918319616*t) := by
  have H := shift_meet (xp ⟨22367604769300761009426529837,86929802416907888059918319616⟩) 39 (xp ⟨786361105170729879237651453,3056125866219417939606503424⟩) 31 (by decide +kernel) t
  have G := shift_meet (yp ⟨786361105170729879237651453,3056125866219417939606503424⟩) 24 (yp ⟨22367604769300761009426529837,86929802416907888059918319616⟩) 32 (by decide +kernel) t
  rw [xp_at,xp_at] at H
  rw [yp_at,yp_at] at G
  exact fun hx => G (ht (H hx))

theorem from468 (z : Nat) (rst : RankedUnion.Lower Joint1001.Candidate (a (468+512*z))) : Transfer (a (468+512*z)) := by
  apply J22EarlyOddSource.route
  by_cases hit : z%68719476736=17681969276
  · have eq : z=17681969276+68719476736*(z/68719476736) := by omega
    rw [eq] at rst ⊢
    rw [show b (468+512*(17681969276+68719476736*(z/68719476736)))=22367604769300761009426529837+86929802416907888059918319616*(z/68719476736) by unfold b; omega]
    apply patch468
    rw [show a (468+512*(17681969276+68719476736*(z/68719476736)))=1690889966054737471175569174785021+6571500711583141217358909416669184*(z/68719476736) by unfold a; omega] at rst
    exact J22Rest28RankedCore.pay 1690889966054737471175569174785021 6571500711583141217358909416669184 786361105170729879237651453 3056125866219417939606503424 (z/68719476736) rst
      (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel)) (by decide +kernel) (by decide +kernel)
  · rw [show b (468+512*z)=1156738632953191981+1264995115589523456*z by unfold b; omega]
    rw [show a (468+512*z)=87444219798308365102077+95627921278110315577344*z by unfold a; omega] at rst
    exact J22Rest28RankedCore.pay 87444219798308365102077 95627921278110315577344 1156738632953191981 1264995115589523456 z rst
      (by decide +kernel) (J22Rest28W468.outside468 z hit) (by decide +kernel) (by decide +kernel)


theorem solves370 : RankedUnion.Solves Joint1001.Candidate J22Rest28W370.Proposed := by
  rintro i ⟨z,rfl⟩ _ _ lower
  exact from370 z lower

theorem solvesCrossings : RankedUnion.Solves Joint1001.Candidate J22Rest28Crossings.Proposed := by
  rintro i ⟨w,z,hw,rfl⟩ _ _ lower
  rcases hw with rfl|rfl
  · exact from125 z lower
  · exact from363 z lower

theorem solves468 : RankedUnion.Solves Joint1001.Candidate J22Rest28W468.Proposed := by
  rintro i ⟨w,z,rfl,rfl⟩ _ _ lower
  exact from468 z lower
end J22Rest28RankedExtras
