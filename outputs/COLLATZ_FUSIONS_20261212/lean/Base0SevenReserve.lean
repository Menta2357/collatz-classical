import Base0Orders10To12
namespace Base0SevenReserve
open CollatzCharacterBridge.CoberturaInverted Base0Orders10To12 Base0Regional574 Base0Variable620 Base0Early620 VecinosResiduals
def Historical (x h p d e : Nat) : Prop :=
  x%1024=620 ∧ B x+1=2^h*d ∧ d%2=1 ∧ sigma (G h d)=p ∧ pivotIndex h d+1=8192*e ∧ e%2=1
def Guard (x h p d e q z : Nat) := Historical x h p d e ∧ (3^12*e)%q=z
namespace Family1
def t (j : Nat) := 48739948+67108864*j
def d (j : Nat) := 104095965+143327232*j
def e (j : Nat) := 6947567+9565938*j
theorem producer (j : Nat) : Guard (t j) 10 1 (d j) (e j) 2 1 := by
  have hm : (3^12*e j)%2=1 := by
    rw [show 3^12*e j=1+2*(1846110977023+2541865828329*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,hm⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
def s (j : Nat) := 2695124212221+3710851743744*j
def r (j : Nat) := 28457234431+39182082048*j
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=1 ∧ (s j+1)%3=1 ∧ (s j+1)%8192=6654 := by unfold s; omega
  refine ⟨⟨0,2695124212223+3710851743744*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,res,_⟩)
    · omega
    · have q : 81*a+25=32*(4^k*c) := by rw [← Nat.mul_assoc]; exact res
      unfold s at f
      omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=3 ∧ (r j+1)%3=2 ∧ (r j+1)%8192=4096 := by unfold r; omega
  refine ⟨⟨0,28457234433+39182082048*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem XW (j : Nat) : Path (X (w (t j))) 2 (8085372636665+11132555231232*j) 1 2 "EO" := by
  have base : Path 10780496848886 2 8085372636665 1 2 "EO" := by unfold Path; decide +kernel
  rw [show X (w (t j))=10780496848886+2^2*(3710851743744*j) by unfold X w t; omega,
      show 8085372636665+11132555231232*j=8085372636665+3^1*(3710851743744*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 0 (8085372636665+11132555231232*j) 0 0 "" := by
  have base : Path 8085372636665 0 8085372636665 0 0 "" := by unfold Path; decide +kernel
  rw [show X (s j)=8085372636665+2^0*(11132555231232*j) by unfold X s; omega,
      show 8085372636665+11132555231232*j=8085372636665+3^0*(11132555231232*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 24 (85371703295+117546246144*j) 9 792599 "OOEEEOOOOOEEEEEEOEEOEEEE" := by
  have base : Path 72768353729987 24 85371703295 9 792599 "OOEEEOOOOOEEEEEEOEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (s j)=72768353729987+2^24*(5971968*j) by unfold Y s; omega,
      show 85371703295+117546246144*j=85371703295+3^9*(5971968*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 0 (85371703295+117546246144*j) 0 0 "" := by
  have base : Path 85371703295 0 85371703295 0 0 "" := by unfold Path; decide +kernel
  rw [show X (r j)=85371703295+2^0*(117546246144*j) by unfold X r; omega,
      show 85371703295+117546246144*j=85371703295+3^0*(117546246144*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 0 (768345329657+1057916215296*j) 0 0 "" := by
  have base : Path 768345329657 0 768345329657 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (r j)=768345329657+2^0*(1057916215296*j) by unfold Y r; omega,
      show 768345329657+1057916215296*j=768345329657+3^0*(1057916215296*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 26 (768345329657+1057916215296*j) 12 166294232 "EEEOEEEEOOOEEOEOOEOOEOOOEE" := by
  have base : Path 97024471639976 26 768345329657 12 166294232 "EEEOEEEEOOOEEOEOOEOOEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=97024471639976+2^26*(1990656*j) by unfold Y w t; omega,
      show 768345329657+1057916215296*j=768345329657+3^12*(1990656*j) by omega]
  exact liftPath base _
theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨rs,sw⟩ := prices j
  have ps := ih _ sw (sBase j).1 (sBase j).2
  have pr := ih _ (Nat.lt_trans rs sw) (rBase j).1 (rBase j).2
  intro hx
  have a := (converges_shift _ 2).mpr hx
  rw [(XW j).1,← (Xs j).1] at a
  have b := (converges_shift _ 24).mpr (ps ((converges_shift _ 0).mp a))
  rw [(Ys j).1,← (Xr j).1] at b
  have c := (converges_shift _ 0).mpr (pr ((converges_shift _ 0).mp b))
  rw [(Yr j).1,← (YW j).1] at c
  exact (converges_shift _ 26).mp c
end Family1
namespace Family2
def t (j : Nat) := 3788396+67108864*j
def d (j : Nat) := 8091039+143327232*j
def e (j : Nat) := 1620035+28697814*j
theorem producer (j : Nat) : Guard (t j) 10 3 (d j) (e j) 2 1 := by
  have hm : (3^12*e j)%2=1 := by
    rw [show 3^12*e j=1+2*(430476510217+7625597484987*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,hm⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
def s (j : Nat) := 209483192829+3710851743744*j
def r (j : Nat) := 3317831679+58773123072*j
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=1 ∧ (s j+1)%3=1 ∧ (s j+1)%8192=6654 := by unfold s; omega
  refine ⟨⟨0,209483192831+3710851743744*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,res,_⟩)
    · omega
    · have q : 81*a+25=32*(4^k*c) := by rw [← Nat.mul_assoc]; exact res
      unfold s at f
      omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=3 ∧ (r j+1)%3=1 ∧ (r j+1)%4096=2048 := by unfold r; omega
  refine ⟨⟨0,3317831681+58773123072*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem XW (j : Nat) : Path (X (w (t j))) 2 (628449578489+11132555231232*j) 1 2 "EO" := by
  have base : Path 837932771318 2 628449578489 1 2 "EO" := by unfold Path; decide +kernel
  rw [show X (w (t j))=837932771318+2^2*(3710851743744*j) by unfold X w t; omega,
      show 628449578489+11132555231232*j=628449578489+3^1*(3710851743744*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 0 (628449578489+11132555231232*j) 0 0 "" := by
  have base : Path 628449578489 0 628449578489 0 0 "" := by unfold Path; decide +kernel
  rw [show X (s j)=628449578489+2^0*(11132555231232*j) by unfold X s; omega,
      show 628449578489+11132555231232*j=628449578489+3^0*(11132555231232*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 25 (9953495039+176319369216*j) 10 6572101 "OOEEEOOOOOEEEEEEOEEOEEOEE" := by
  have base : Path 5656046206403 25 9953495039 10 6572101 "OOEEEOOOOOEEEEEEOEEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (s j)=5656046206403+2^25*(2985984*j) by unfold Y s; omega,
      show 9953495039+176319369216*j=9953495039+3^10*(2985984*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 0 (9953495039+176319369216*j) 0 0 "" := by
  have base : Path 9953495039 0 9953495039 0 0 "" := by unfold Path; decide +kernel
  rw [show X (r j)=9953495039+2^0*(176319369216*j) by unfold X r; omega,
      show 9953495039+176319369216*j=9953495039+3^0*(176319369216*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 0 (89581455353+1586874322944*j) 0 0 "" := by
  have base : Path 89581455353 0 89581455353 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (r j)=89581455353+2^0*(1586874322944*j) by unfold Y r; omega,
      show 89581455353+1586874322944*j=89581455353+3^0*(1586874322944*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 27 (89581455353+1586874322944*j) 13 515659912 "EEEOEEEEOOOEEOEOOEOOEOOOOEE" := by
  have base : Path 7541394941864 27 89581455353 13 515659912 "EEEOEEEEOOOEEOEOOEOOEOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=7541394941864+2^27*(995328*j) by unfold Y w t; omega,
      show 89581455353+1586874322944*j=89581455353+3^13*(995328*j) by omega]
  exact liftPath base _
theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨rs,sw⟩ := prices j
  have ps := ih _ sw (sBase j).1 (sBase j).2
  have pr := ih _ (Nat.lt_trans rs sw) (rBase j).1 (rBase j).2
  intro hx
  have a := (converges_shift _ 2).mpr hx
  rw [(XW j).1,← (Xs j).1] at a
  have b := (converges_shift _ 25).mpr (ps ((converges_shift _ 0).mp a))
  rw [(Ys j).1,← (Xr j).1] at b
  have c := (converges_shift _ 0).mpr (pr ((converges_shift _ 0).mp b))
  rw [(Yr j).1,← (YW j).1] at c
  exact (converges_shift _ 27).mp c
end Family2
namespace Family3
def t (j : Nat) := 18666092+134217728*j
def d (j : Nat) := 19932981+143327232*j
def e (j : Nat) := 11973293+86093442*j
theorem producer (j : Nat) : Guard (t j) 11 3 (d j) (e j) 2 1 := by
  have hm : (3^12*e j)%2=1 := by
    rw [show 3^12*e j=1+2*(3181549402606+22876792454961*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,hm⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
def s (j : Nat) := 1161180304701+8349416423424*j
def r (j : Nat) := 551107058676+3962711310336*j
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=1 ∧ (s j+1)%3=1 ∧ (s j+1)%8192=5438 := by unfold s; omega
  refine ⟨⟨0,1161180304703+8349416423424*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,res,_⟩)
    · omega
    · have q : 81*a+25=32*(4^k*c) := by rw [← Nat.mul_assoc]; exact res
      unfold s at f
      omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=0 ∧ (r j+1)%3=1 ∧ (r j+1)%8192=7157 := by unfold r; omega
  refine ⟨⟨1,275553529339+1981355655168*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,res,phase⟩ | ⟨a,k,c,f,_,_⟩)
    · unfold r at f
      cases k with
      | zero => simp at res phase; omega
      | succ k =>
        have eq : 2*4^(k+1)*c=8*(4^k*c) := by rw [Nat.pow_succ]; change 2*(4^k*4)*c=(2*4)*(4^k*c); ac_rfl
        rw [eq] at res
        omega
    · omega
theorem XW (j : Nat) : Path (X (w (t j))) 5 (3483540914105+25048249270272*j) 3 46 "EOOEO" := by
  have base : Path 4128641083382 5 3483540914105 3 46 "EOOEO" := by unfold Path; decide +kernel
  rw [show X (w (t j))=4128641083382+2^5*(927712935936*j) by unfold X w t; omega,
      show 3483540914105+25048249270272*j=3483540914105+3^3*(927712935936*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 0 (3483540914105+25048249270272*j) 0 0 "" := by
  have base : Path 3483540914105 0 3483540914105 0 0 "" := by unfold Path; decide +kernel
  rw [show X (s j)=3483540914105+2^0*(25048249270272*j) by unfold X s; omega,
      show 3483540914105+25048249270272*j=3483540914105+3^0*(25048249270272*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 11 (1239990882023+8916100448256*j) 4 397 "OOEEEOEEOEE" := by
  have base : Path 31351868226947 11 1239990882023 4 397 "OOEEEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (s j)=31351868226947+2^11*(110075314176*j) by unfold Y s; omega,
      show 1239990882023+8916100448256*j=1239990882023+3^4*(110075314176*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 2 (1239990882023+8916100448256*j) 1 2 "EO" := by
  have base : Path 1653321176030 2 1239990882023 1 2 "EO" := by unfold Path; decide +kernel
  rw [show X (r j)=1653321176030+2^2*(2972033482752*j) by unfold X r; omega,
      show 1239990882023+8916100448256*j=1239990882023+3^1*(2972033482752*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 14 (73563912191+528958107648*j) 4 11312 "EEEEOEEOEOEEEO" := by
  have base : Path 14879890584272 14 73563912191 4 11312 "EEEEOEEOEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (r j)=14879890584272+2^14*(6530347008*j) by unfold Y r; omega,
      show 73563912191+528958107648*j=73563912191+3^4*(6530347008*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 28 (73563912191+528958107648*j) 12 191460056 "EEEOEEEEOOOEEOEOOEOOEOOEEOEE" := by
  have base : Path 37157769750440 28 73563912191 12 191460056 "EEEOEEEEOOOEEOEOOEOOEOOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=37157769750440+2^28*(995328*j) by unfold Y w t; omega,
      show 73563912191+528958107648*j=73563912191+3^12*(995328*j) by omega]
  exact liftPath base _
theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨rs,sw⟩ := prices j
  have ps := ih _ sw (sBase j).1 (sBase j).2
  have pr := ih _ (Nat.lt_trans rs sw) (rBase j).1 (rBase j).2
  intro hx
  have a := (converges_shift _ 5).mpr hx
  rw [(XW j).1,← (Xs j).1] at a
  have b := (converges_shift _ 11).mpr (ps ((converges_shift _ 0).mp a))
  rw [(Ys j).1,← (Xr j).1] at b
  have c := (converges_shift _ 14).mpr (pr ((converges_shift _ 2).mp b))
  rw [(Yr j).1,← (YW j).1] at c
  exact (converges_shift _ 28).mp c
end Family3
namespace Family4
def t (j : Nat) := 123128428+268435456*j
def d (j : Nat) := 65742645+143327232*j
def e (j : Nat) := 39490127+86093442*j
theorem producer (j : Nat) : Guard (t j) 12 1 (d j) (e j) 2 1 := by
  have hm : (3^12*e j)%2=1 := by
    rw [show 3^12*e j=1+2*(10493336291503+22876792454961*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,hm⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
def s (j : Nat) := 6901399901514+15045919506432*j
def r (j : Nat) := 5176049926134+11284439629824*j
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=2 ∧ (s j+1)%3=1 ∧ (s j+1)%8192=5451 := by unfold s; omega
  refine ⟨⟨2,1725349975379+3761479876608*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=2 ∧ (r j+1)%3=1 ∧ (r j+1)%8192=8183 := by unfold r; omega
  refine ⟨⟨3,647006240767+1410554953728*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem XW (j : Nat) : Path (X (w (t j))) 27 (970509361151+2115832430592*j) 14 377072314 "EOOEOOEOOEOEEEOEEEEOOOOOOEE" := by
  have base : Path 27234038409206 27 970509361151 14 377072314 "EOOEOOEOOEOEEEOEEEEOOOOOOEE" := by unfold Path; decide +kernel
  rw [show X (w (t j))=27234038409206+2^27*(442368*j) by unfold X w t; omega,
      show 970509361151+2115832430592*j=970509361151+3^14*(442368*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 6 (970509361151+2115832430592*j) 1 32 "EEEEEO" := by
  have base : Path 20704199704544 6 970509361151 1 32 "EEEEEO" := by unfold Path; decide +kernel
  rw [show X (s j)=20704199704544+2^6*(705277476864*j) by unfold X s; omega,
      show 970509361151+2115832430592*j=970509361151+3^1*(705277476864*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 8 (6550938187766+14281868906496*j) 2 14 "EOEOEEEE" := by
  have base : Path 186337797340898 8 6550938187766 2 14 "EOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (s j)=186337797340898+2^8*(1586874322944*j) by unfold Y s; omega,
      show 6550938187766+14281868906496*j=6550938187766+3^2*(1586874322944*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 6 (6550938187766+14281868906496*j) 3 116 "EEOEOO" := by
  have base : Path 15528149778404 6 6550938187766 3 116 "EEOEOO" := by unfold Path; decide +kernel
  rw [show X (r j)=15528149778404+2^6*(528958107648*j) by unfold X r; omega,
      show 6550938187766+14281868906496*j=6550938187766+3^3*(528958107648*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 13 (4145515571945+9037745167392*j) 5 3406 "EOOEEEOEEOOEE" := by
  have base : Path 139753348005638 13 4145515571945 5 3406 "EOOEEEOEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (r j)=139753348005638+2^13*(37192366944*j) by unfold Y r; omega,
      show 4145515571945+9037745167392*j=4145515571945+3^5*(37192366944*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 36 (4145515571945+9037745167392*j) 19 634830461768 "EEEOEEEEOOOEEOEOOEOOEOOEOEOOEOOEOOEO" := by
  have base : Path 245106345682856 36 4145515571945 19 634830461768 "EEEOEEEEOOOEEOEOOEOOEOOEOEOOEOOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=245106345682856+2^36*(7776*j) by unfold Y w t; omega,
      show 4145515571945+9037745167392*j=4145515571945+3^19*(7776*j) by omega]
  exact liftPath base _
theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨rs,sw⟩ := prices j
  have ps := ih _ sw (sBase j).1 (sBase j).2
  have pr := ih _ (Nat.lt_trans rs sw) (rBase j).1 (rBase j).2
  intro hx
  have a := (converges_shift _ 27).mpr hx
  rw [(XW j).1,← (Xs j).1] at a
  have b := (converges_shift _ 8).mpr (ps ((converges_shift _ 6).mp a))
  rw [(Ys j).1,← (Xr j).1] at b
  have c := (converges_shift _ 13).mpr (pr ((converges_shift _ 6).mp b))
  rw [(Yr j).1,← (YW j).1] at c
  exact (converges_shift _ 36).mp c
end Family4
namespace Family5
def t (j : Nat) := 227590764+268435456*j
def d (j : Nat) := 243037599+286654464*j
def e (j : Nat) := 48662405+57395628*j
theorem producer (j : Nat) : Guard (t j) 11 1 (d j) (e j) 4 1 := by
  have hm : (3^12*e j)%4=1 := by
    rw [show 3^12*e j=1+4*(6465299293901+7625597484987*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,hm⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
def s (j : Nat) := 221218223442+260919263232*j
def r (j : Nat) := 44293602417+52242776064*j
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=2 ∧ (s j+1)%3=1 ∧ (s j+1)%8192=5459 := by unfold s; omega
  refine ⟨⟨2,55304555861+65229815808*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=1 ∧ (r j+1)%3=1 ∧ (r j+1)%8192=7282 := by unfold r; omega
  refine ⟨⟨0,44293602419+52242776064*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,res,_⟩)
    · omega
    · have q : 81*a+25=32*(4^k*c) := by rw [← Nat.mul_assoc]; exact res
      unfold r at f
      omega
theorem XW (j : Nat) : Path (X (w (t j))) 19 (629953456607+743008370688*j) 8 38986 "EOOEOOEOOEOEEEOEEEE" := by
  have base : Path 50339435735030 19 629953456607 8 38986 "EOOEOOEOOEOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show X (w (t j))=50339435735030+2^19*(113246208*j) by unfold X w t; omega,
      show 629953456607+743008370688*j=629953456607+3^8*(113246208*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 8 (629953456607+743008370688*j) 5 1688 "EEEOOOOO" := by
  have base : Path 663654670328 8 629953456607 5 1688 "EEEOOOOO" := by unfold Path; decide +kernel
  rw [show X (s j)=663654670328+2^8*(3057647616*j) by unfold X s; omega,
      show 629953456607+743008370688*j=629953456607+3^5*(3057647616*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 18 (49830302720+58773123072*j) 7 161282 "EOEEOOEEOEOOEEEEEO" := by
  have base : Path 5972892032954 18 49830302720 7 161282 "EOEEOOEEOEOOEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (s j)=5972892032954+2^18*(26873856*j) by unfold Y s; omega,
      show 49830302720+58773123072*j=49830302720+3^7*(26873856*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 3 (49830302720+58773123072*j) 1 1 "OEE" := by
  have base : Path 132880807253 3 49830302720 1 1 "OEE" := by unfold Path; decide +kernel
  rw [show X (r j)=132880807253+2^3*(19591041024*j) by unfold X r; omega,
      show 49830302720+58773123072*j=49830302720+3^1*(19591041024*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 15 (58187693645111+68630377364883*j) 13 1586131 "OOOOOOOOOOOOOEE" := by
  have base : Path 1195927265279 15 58187693645111 13 1586131 "OOOOOOOOOOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (r j)=1195927265279+2^15*(43046721*j) by unfold Y r; omega,
      show 58187693645111+68630377364883*j=58187693645111+3^13*(43046721*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 41 (58187693645111+68630377364883*j) 24 297354177668440 "EEEOEEEEOOOEEOEOOEOOEOOEEEEOOOOOOOOOOOOEO" := by
  have base : Path 453054921615272 41 58187693645111 24 297354177668440 "EEEOEEEEOOOEEOEOOEOOEOOEEEEOOOOOOOOOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=453054921615272+2^41*(243*j) by unfold Y w t; omega,
      show 58187693645111+68630377364883*j=58187693645111+3^24*(243*j) by omega]
  exact liftPath base _
theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨rs,sw⟩ := prices j
  have ps := ih _ sw (sBase j).1 (sBase j).2
  have pr := ih _ (Nat.lt_trans rs sw) (rBase j).1 (rBase j).2
  intro hx
  have a := (converges_shift _ 19).mpr hx
  rw [(XW j).1,← (Xs j).1] at a
  have b := (converges_shift _ 18).mpr (ps ((converges_shift _ 8).mp a))
  rw [(Ys j).1,← (Xr j).1] at b
  have c := (converges_shift _ 15).mpr (pr ((converges_shift _ 3).mp b))
  rw [(Yr j).1,← (YW j).1] at c
  exact (converges_shift _ 41).mp c
end Family5
namespace Family6
def t (j : Nat) := 431237740+536870912*j
def d (j : Nat) := 230253159+286654464*j
def e (j : Nat) := 414923669+516560652*j
theorem producer (j : Nat) : Guard (t j) 12 3 (d j) (e j) 4 1 := by
  have hm : (3^12*e j)%4=1 := by
    rw [show 3^12*e j=1+4*(55126862394257+68630377364883*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,hm⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
def s (j : Nat) := 23845722118653+29686813949952*j
def r (j : Nat) := 4774529505019+5944066965504*j
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=1 ∧ (s j+1)%3=1 ∧ (s j+1)%8192=6654 := by unfold s; omega
  refine ⟨⟨0,23845722118655+29686813949952*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,res,_⟩)
    · omega
    · have q : 81*a+25=32*(4^k*c) := by rw [← Nat.mul_assoc]; exact res
      unfold s at f
      omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=3 ∧ (r j+1)%3=2 ∧ (r j+1)%8192=5884 := by unfold r; omega
  refine ⟨⟨0,4774529505021+5944066965504*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem XW (j : Nat) : Path (X (w (t j))) 2 (71537166355961+89060441849856*j) 1 2 "EO" := by
  have base : Path 95382888474614 2 71537166355961 1 2 "EO" := by unfold Path; decide +kernel
  rw [show X (w (t j))=95382888474614+2^2*(29686813949952*j) by unfold X w t; omega,
      show 71537166355961+89060441849856*j=71537166355961+3^1*(29686813949952*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 0 (71537166355961+89060441849856*j) 0 0 "" := by
  have base : Path 71537166355961 0 71537166355961 0 0 "" := by unfold Path; decide +kernel
  rw [show X (s j)=71537166355961+2^0*(89060441849856*j) by unfold X s; omega,
      show 71537166355961+89060441849856*j=71537166355961+3^0*(89060441849856*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 16 (21485382772589+26748301344768*j) 7 7967 "OOEEEOOOOOEEEEEE" := by
  have base : Path 643834497203651 16 21485382772589 7 7967 "OOEEEOOOOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (s j)=643834497203651+2^16*(12230590464*j) by unfold Y s; omega,
      show 21485382772589+26748301344768*j=21485382772589+3^7*(12230590464*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 1 (21485382772589+26748301344768*j) 1 1 "O" := by
  have base : Path 14323588515059 1 21485382772589 1 1 "O" := by unfold Path; decide +kernel
  rw [show X (r j)=14323588515059+2^1*(8916100448256*j) by unfold X r; omega,
      show 21485382772589+26748301344768*j=21485382772589+3^1*(8916100448256*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 25 (55126862394257+68630377364883*j) 15 1777784593 "OEEOEEEEOEOEEOOOOOOOOOOEO" := by
  have base : Path 128912296635533 25 55126862394257 15 1777784593 "OEEOEEEEOEOEEOOOOOOOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (r j)=128912296635533+2^25*(4782969*j) by unfold Y r; omega,
      show 55126862394257+68630377364883*j=55126862394257+3^15*(4782969*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 42 (55126862394257+68630377364883*j) 24 234391718716760 "EEEOEEEEOOOEEOEOOEOOEOOEOEEEOOOOOOOOOOOOEE" := by
  have base : Path 858445996271528 42 55126862394257 24 234391718716760 "EEEOEEEEOOOEEOEOOEOOEOOEOEEEOOOOOOOOOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=858445996271528+2^42*(243*j) by unfold Y w t; omega,
      show 55126862394257+68630377364883*j=55126862394257+3^24*(243*j) by omega]
  exact liftPath base _
theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨rs,sw⟩ := prices j
  have ps := ih _ sw (sBase j).1 (sBase j).2
  have pr := ih _ (Nat.lt_trans rs sw) (rBase j).1 (rBase j).2
  intro hx
  have a := (converges_shift _ 2).mpr hx
  rw [(XW j).1,← (Xs j).1] at a
  have b := (converges_shift _ 16).mpr (ps ((converges_shift _ 0).mp a))
  rw [(Ys j).1,← (Xr j).1] at b
  have c := (converges_shift _ 25).mpr (pr ((converges_shift _ 1).mp b))
  rw [(Yr j).1,← (YW j).1] at c
  exact (converges_shift _ 42).mp c
end Family6
namespace Family7
def t (j : Nat) := 93373036+268435456*j
def d (j : Nat) := 99710367+286654464*j
def e (j : Nat) := 19964591+57395628*j
theorem producer (j : Nat) : Guard (t j) 11 1 (d j) (e j) 4 3 := by
  have hm : (3^12*e j)%4=3 := by
    rw [show 3^12*e j=3+4*(2652500551407+7625597484987*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,hm⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
def s (j : Nat) := 5163155446269+14843406974976*j
def r (j : Nat) := 1033797085051+2972033482752*j
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=1 ∧ (s j+1)%3=1 ∧ (s j+1)%8192=6654 := by unfold s; omega
  refine ⟨⟨0,5163155446271+14843406974976*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,res,_⟩)
    · omega
    · have q : 81*a+25=32*(4^k*c) := by rw [← Nat.mul_assoc]; exact res
      unfold s at f
      omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=3 ∧ (r j+1)%3=2 ∧ (r j+1)%8192=1916 := by unfold r; omega
  refine ⟨⟨0,1033797085053+2972033482752*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem XW (j : Nat) : Path (X (w (t j))) 2 (15489466338809+44530220924928*j) 1 2 "EO" := by
  have base : Path 20652621785078 2 15489466338809 1 2 "EO" := by unfold Path; decide +kernel
  rw [show X (w (t j))=20652621785078+2^2*(14843406974976*j) by unfold X w t; omega,
      show 15489466338809+44530220924928*j=15489466338809+3^1*(14843406974976*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 0 (15489466338809+44530220924928*j) 0 0 "" := by
  have base : Path 15489466338809 0 15489466338809 0 0 "" := by unfold Path; decide +kernel
  rw [show X (s j)=15489466338809+2^0*(44530220924928*j) by unfold X s; omega,
      show 15489466338809+44530220924928*j=15489466338809+3^0*(44530220924928*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 16 (4652086882733+13374150672384*j) 7 7967 "OOEEEOOOOOEEEEEE" := by
  have base : Path 139405197049283 16 4652086882733 7 7967 "OOEEEOOOOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (s j)=139405197049283+2^16*(6115295232*j) by unfold Y s; omega,
      show 4652086882733+13374150672384*j=4652086882733+3^7*(6115295232*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 1 (4652086882733+13374150672384*j) 1 1 "O" := by
  have base : Path 3101391255155 1 4652086882733 1 1 "O" := by unfold Path; decide +kernel
  rw [show X (r j)=3101391255155+2^1*(4458050224128*j) by unfold X r; omega,
      show 4652086882733+13374150672384*j=4652086882733+3^1*(4458050224128*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 24 (7957501654223+22876792454961*j) 14 749920475 "OEEOEEEOEEEEOOOOOOOOOOEO" := by
  have base : Path 27912521296397 24 7957501654223 14 749920475 "OEEOEEEOEEEEOOOOOOOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (r j)=27912521296397+2^24*(4782969*j) by unfold Y r; omega,
      show 7957501654223+22876792454961*j=7957501654223+3^14*(4782969*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 41 (7957501654223+22876792454961*j) 23 98751555346888 "EEEOEEEEOOOEEOEOOEOOEOOEEEEOOOOOOOOOOOOEE" := by
  have base : Path 185873596065704 41 7957501654223 23 98751555346888 "EEEOEEEEOOOEEOEOOEOOEOOEEEEOOOOOOOOOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=185873596065704+2^41*(243*j) by unfold Y w t; omega,
      show 7957501654223+22876792454961*j=7957501654223+3^23*(243*j) by omega]
  exact liftPath base _
theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨rs,sw⟩ := prices j
  have ps := ih _ sw (sBase j).1 (sBase j).2
  have pr := ih _ (Nat.lt_trans rs sw) (rBase j).1 (rBase j).2
  intro hx
  have a := (converges_shift _ 2).mpr hx
  rw [(XW j).1,← (Xs j).1] at a
  have b := (converges_shift _ 16).mpr (ps ((converges_shift _ 0).mp a))
  rw [(Ys j).1,← (Xr j).1] at b
  have c := (converges_shift _ 24).mpr (pr ((converges_shift _ 1).mp b))
  rw [(Yr j).1,← (YW j).1] at c
  exact (converges_shift _ 41).mp c
end Family7
namespace Family8
def t (j : Nat) := 162802284+536870912*j
def d (j : Nat) := 86925927+286654464*j
def e (j : Nat) := 156643343+516560652*j
theorem producer (j : Nat) : Guard (t j) 12 3 (d j) (e j) 4 3 := by
  have hm : (3^12*e j)%4=3 := by
    rw [show 3^12*e j=3+4*(20811673711815+68630377364883*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,hm⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
end Family8
end Base0SevenReserve
