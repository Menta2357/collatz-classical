import Base0LongGuardCheck
namespace Base0LongSix
open Base0LongGuardCheck CollatzCharacterBridge.CoberturaInverted Base0Orders10To12 Base0Regional574 Base0Variable620 Base0Early620 VecinosResiduals
namespace Phase10_1
def t (j : Nat) := 1726461548+2147483648*j
def s (j : Nat) := 95466417805821+118747255799808*j
def r (j : Nat) := 1008009285631+1253826625536*j
def d (j : Nat) := 3687276765+4586471424*j
def e (j : Nat) := 246096017+306110016*j
theorem producer (j : Nat) : Guard (t j) 10 1 (d j) (e j) := by
  have m : (3^12*e j)%64=1 := by
    rw [show 3^12*e j=1+64*(2043523646414+2541865828329*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨?_,?_,?_,?_,?_,?_,m⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=1 ∧ (s j+1)%3=1 ∧ (s j+1)%8192=6654 := by unfold s; omega
  refine ⟨⟨0,95466417805823+118747255799808*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,res,_⟩)
    · omega
    · have q : 81*a+25=32*(4^k*c) := by rw [← Nat.mul_assoc]; exact res
      unfold s at f
      omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=3 ∧ (r j+1)%3=2 ∧ (r j+1)%8192=4096 := by unfold r; omega
  refine ⟨⟨0,1008009285633+1253826625536*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem XW (j : Nat) : Path (X (w (t j))) 2 (286399253417465+356241767399424*j) 1 2 "EO" := by
  have base : Path 381865671223286 2 286399253417465 1 2 "EO" := by unfold Path; decide +kernel
  rw [show X (w (t j))=381865671223286+2^2*(118747255799808*j) by unfold X w t; omega,
      show 286399253417465+356241767399424*j=286399253417465+3^1*(118747255799808*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 0 (286399253417465+356241767399424*j) 0 0 "" := by
  have base : Path 286399253417465 0 286399253417465 0 0 "" := by unfold Path; decide +kernel
  rw [show X (s j)=286399253417465+2^0*(356241767399424*j) by unfold X s; omega,
      show 286399253417465+356241767399424*j=286399253417465+3^0*(356241767399424*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 24 (3024027856895+3761479876608*j) 9 792599 "OOEEEOOOOOEEEEEEOEEOEEEE" := by
  have base : Path 2577593280757187 24 3024027856895 9 792599 "OOEEEOOOOOEEEEEEOEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (s j)=2577593280757187+2^24*(191102976*j) by unfold Y s; omega,
      show 3024027856895+3761479876608*j=3024027856895+3^9*(191102976*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 0 (3024027856895+3761479876608*j) 0 0 "" := by
  have base : Path 3024027856895 0 3024027856895 0 0 "" := by unfold Path; decide +kernel
  rw [show X (r j)=3024027856895+2^0*(3761479876608*j) by unfold X r; omega,
      show 3024027856895+3761479876608*j=3024027856895+3^0*(3761479876608*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 0 (27216250712057+33853318889472*j) 0 0 "" := by
  have base : Path 27216250712057 0 27216250712057 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (r j)=27216250712057+2^0*(33853318889472*j) by unfold Y r; omega,
      show 27216250712057+33853318889472*j=27216250712057+3^0*(33853318889472*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 26 (27216250712057+33853318889472*j) 12 166294232 "EEEOEEEEOOOEEOEOOEOOEOOOEE" := by
  have base : Path 3436791041009576 26 27216250712057 12 166294232 "EEEOEEEEOOOEEOEOOEOOEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=3436791041009576+2^26*(63700992*j) by unfold Y w t; omega,
      show 27216250712057+33853318889472*j=27216250712057+3^12*(63700992*j) by omega]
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
end Phase10_1
namespace Phase10_3
def t (j : Nat) := 1413074540+2147483648*j
def s (j : Nat) := 78137369811453+118747255799808*j
def r (j : Nat) := 1237553416191+1880739938304*j
def d (j : Nat) := 3017962911+4586471424*j
def e (j : Nat) := 604274129+918330048*j
theorem producer (j : Nat) : Guard (t j) 10 3 (d j) (e j) := by
  have m : (3^12*e j)%64=1 := by
    rw [show 3^12*e j=1+64*(5017750740467+7625597484987*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨?_,?_,?_,?_,?_,?_,m⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=1 ∧ (s j+1)%3=1 ∧ (s j+1)%8192=6654 := by unfold s; omega
  refine ⟨⟨0,78137369811455+118747255799808*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,res,_⟩)
    · omega
    · have q : 81*a+25=32*(4^k*c) := by rw [← Nat.mul_assoc]; exact res
      unfold s at f
      omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=3 ∧ (r j+1)%3=1 ∧ (r j+1)%8192=2048 := by unfold r; omega
  refine ⟨⟨0,1237553416193+1880739938304*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem XW (j : Nat) : Path (X (w (t j))) 2 (234412109434361+356241767399424*j) 1 2 "EO" := by
  have base : Path 312549479245814 2 234412109434361 1 2 "EO" := by unfold Path; decide +kernel
  rw [show X (w (t j))=312549479245814+2^2*(118747255799808*j) by unfold X w t; omega,
      show 234412109434361+356241767399424*j=234412109434361+3^1*(118747255799808*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 0 (234412109434361+356241767399424*j) 0 0 "" := by
  have base : Path 234412109434361 0 234412109434361 0 0 "" := by unfold Path; decide +kernel
  rw [show X (s j)=234412109434361+2^0*(356241767399424*j) by unfold X s; omega,
      show 234412109434361+356241767399424*j=234412109434361+3^0*(356241767399424*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 25 (3712660248575+5642219814912*j) 10 6572101 "OOEEEOOOOOEEEEEEOEEOEEOEE" := by
  have base : Path 2109708984909251 25 3712660248575 10 6572101 "OOEEEOOOOOEEEEEEOEEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (s j)=2109708984909251+2^25*(95551488*j) by unfold Y s; omega,
      show 3712660248575+5642219814912*j=3712660248575+3^10*(95551488*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 0 (3712660248575+5642219814912*j) 0 0 "" := by
  have base : Path 3712660248575 0 3712660248575 0 0 "" := by unfold Path; decide +kernel
  rw [show X (r j)=3712660248575+2^0*(5642219814912*j) by unfold X r; omega,
      show 3712660248575+5642219814912*j=3712660248575+3^0*(5642219814912*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 0 (33413942237177+50779978334208*j) 0 0 "" := by
  have base : Path 33413942237177 0 33413942237177 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (r j)=33413942237177+2^0*(50779978334208*j) by unfold Y r; omega,
      show 33413942237177+50779978334208*j=33413942237177+3^0*(50779978334208*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 27 (33413942237177+50779978334208*j) 13 515659912 "EEEOEEEEOOOEEOEOOEOOEOOOOEE" := by
  have base : Path 2812945313212328 27 33413942237177 13 515659912 "EEEOEEEEOOOEEOEOOEOOEOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=2812945313212328+2^27*(31850496*j) by unfold Y w t; omega,
      show 33413942237177+50779978334208*j=33413942237177+3^13*(31850496*j) by omega]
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
end Phase10_3
namespace Phase11_1
def t (j : Nat) := 2643509868+4294967296*j
def s (j : Nat) := 49389944351398+80244904034304*j
def r (j : Nat) := 25031892219594+40669853253264*j
def d (j : Nat) := 2822927775+4586471424*j
def e (j : Nat) := 565223057+918330048*j
theorem producer (j : Nat) : Guard (t j) 11 1 (d j) (e j) := by
  have m : (3^12*e j)%64=1 := by
    rw [show 3^12*e j=1+64*(4693479791174+7625597484987*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨?_,?_,?_,?_,?_,?_,m⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=2 ∧ (s j+1)%3=2 ∧ (s j+1)%8192=2727 := by unfold s; omega
  refine ⟨⟨3,6173743043925+10030613004288*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=2 ∧ (r j+1)%3=1 ∧ (r j+1)%16=11 := by unfold r; omega
  refine ⟨⟨2,6257973054899+10167463313316*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem XW (j : Nat) : Path (X (w (t j))) 23 (37042458263549+60183678025728*j) 12 37236586 "EOOEOOEOOEOEEEOEEEEOOOO" := by
  have base : Path 584702086834166 23 37042458263549 12 37236586 "EOOEOOEOOEOEEEOEEEEOOOO" := by unfold Path; decide +kernel
  rw [show X (w (t j))=584702086834166+2^23*(113246208*j) by unfold X w t; omega,
      show 37042458263549+60183678025728*j=37042458263549+3^12*(113246208*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 2 (37042458263549+60183678025728*j) 0 0 "EE" := by
  have base : Path 148169833054196 2 37042458263549 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (s j)=148169833054196+2^2*(60183678025728*j) by unfold X s; omega,
      show 37042458263549+60183678025728*j=37042458263549+3^0*(60183678025728*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 20 (75095676658784+122009559759792*j) 10 5997050 "EOOEOEEEOEEEEOOOOOEO" := by
  have base : Path 1333528497487766 20 75095676658784 10 5997050 "EOOEOEEEOEEEEOOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (s j)=1333528497487766+2^20*(2066242608*j) by unfold Y s; omega,
      show 75095676658784+122009559759792*j=75095676658784+3^10*(2066242608*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 0 (75095676658784+122009559759792*j) 0 0 "" := by
  have base : Path 75095676658784 0 75095676658784 0 0 "" := by unfold Path; decide +kernel
  rw [show X (r j)=75095676658784+2^0*(122009559759792*j) by unfold X r; omega,
      show 75095676658784+122009559759792*j=75095676658784+3^0*(122009559759792*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 0 (675861089929058+1098086037838128*j) 0 0 "" := by
  have base : Path 675861089929058 0 675861089929058 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (r j)=675861089929058+2^0*(1098086037838128*j) by unfold Y r; omega,
      show 675861089929058+1098086037838128*j=675861089929058+3^0*(1098086037838128*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 41 (675861089929058+1098086037838128*j) 24 297354177668440 "EEEOEEEEOOOEEOEOOEOOEOOEEEEOOOOOOOOOOOOEO" := by
  have base : Path 5262318781507496 41 675861089929058 24 297354177668440 "EEEOEEEEOOOEEOEOOEOOEOOEEEEOOOOOOOOOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=5262318781507496+2^41*(3888*j) by unfold Y w t; omega,
      show 675861089929058+1098086037838128*j=675861089929058+3^24*(3888*j) by omega]
  exact liftPath base _
theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨rs,sw⟩ := prices j
  have ps := ih _ sw (sBase j).1 (sBase j).2
  have pr := ih _ (Nat.lt_trans rs sw) (rBase j).1 (rBase j).2
  intro hx
  have a := (converges_shift _ 23).mpr hx
  rw [(XW j).1,← (Xs j).1] at a
  have b := (converges_shift _ 20).mpr (ps ((converges_shift _ 2).mp a))
  rw [(Ys j).1,← (Xr j).1] at b
  have c := (converges_shift _ 0).mpr (pr ((converges_shift _ 0).mp b))
  rw [(Yr j).1,← (YW j).1] at c
  exact (converges_shift _ 41).mp c
end Phase11_1
namespace Phase11_3
def t (j : Nat) := 2434585196+4294967296*j
def s (j : Nat) := 151450675926333+267181325549568*j
def r (j : Nat) := 71879910644724+126806761930752*j
def d (j : Nat) := 2599823157+4586471424*j
def e (j : Nat) := 1561655249+2754990144*j
theorem producer (j : Nat) : Guard (t j) 11 3 (d j) (e j) := by
  have m : (3^12*e j)%64=1 := by
    rw [show 3^12*e j=1+64*(12967619174747+22876792454961*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨?_,?_,?_,?_,?_,?_,m⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=1 ∧ (s j+1)%3=1 ∧ (s j+1)%8192=5438 := by unfold s; omega
  refine ⟨⟨0,151450675926335+267181325549568*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,res,_⟩)
    · omega
    · have q : 81*a+25=32*(4^k*c) := by rw [← Nat.mul_assoc]; exact res
      unfold s at f
      omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=0 ∧ (r j+1)%3=1 ∧ (r j+1)%8192=7157 := by unfold r; omega
  refine ⟨⟨1,35939955322363+63403380965376*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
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
theorem XW (j : Nat) : Path (X (w (t j))) 5 (454352027779001+801543976648704*j) 3 46 "EOOEO" := by
  have base : Path 538491292182518 5 454352027779001 3 46 "EOOEO" := by unfold Path; decide +kernel
  rw [show X (w (t j))=538491292182518+2^5*(29686813949952*j) by unfold X w t; omega,
      show 454352027779001+801543976648704*j=454352027779001+3^3*(29686813949952*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 0 (454352027779001+801543976648704*j) 0 0 "" := by
  have base : Path 454352027779001 0 454352027779001 0 0 "" := by unfold Path; decide +kernel
  rw [show X (s j)=454352027779001+2^0*(801543976648704*j) by unfold X s; omega,
      show 454352027779001+801543976648704*j=454352027779001+3^0*(801543976648704*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 11 (161729798950631+285315214344192*j) 4 397 "OOEEEOEEOEE" := by
  have base : Path 4089168250011011 11 161729798950631 4 397 "OOEEEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (s j)=4089168250011011+2^11*(3522410053632*j) by unfold Y s; omega,
      show 161729798950631+285315214344192*j=161729798950631+3^4*(3522410053632*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 2 (161729798950631+285315214344192*j) 1 2 "EO" := by
  have base : Path 215639731934174 2 161729798950631 1 2 "EO" := by unfold Path; decide +kernel
  rw [show X (r j)=215639731934174+2^2*(95105071448064*j) by unfold X r; omega,
      show 161729798950631+285315214344192*j=161729798950631+3^1*(95105071448064*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 14 (9594809849855+16926659444736*j) 4 11312 "EEEEOEEOEOEEEO" := by
  have base : Path 1940757587407568 14 9594809849855 4 11312 "EEEEOEEOEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (r j)=1940757587407568+2^14*(208971104256*j) by unfold Y r; omega,
      show 9594809849855+16926659444736*j=9594809849855+3^4*(208971104256*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 28 (9594809849855+16926659444736*j) 12 191460056 "EEEOEEEEOOOEEOEOOEOOEOOEEOEE" := by
  have base : Path 4846421629642664 28 9594809849855 12 191460056 "EEEOEEEEOOOEEOEOOEOOEOOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=4846421629642664+2^28*(31850496*j) by unfold Y w t; omega,
      show 9594809849855+16926659444736*j=9594809849855+3^12*(31850496*j) by omega]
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
end Phase11_3
namespace Phase12_1
def t (j : Nat) := 391563884+8589934592*j
def s (j : Nat) := 21947319407946+481469424205824*j
def r (j : Nat) := 16460489555958+361102068154368*j
def d (j : Nat) := 209069877+4586471424*j
def e (j : Nat) := 125583569+2754990144*j
theorem producer (j : Nat) : Guard (t j) 12 1 (d j) (e j) := by
  have m : (3^12*e j)%64=1 := by
    rw [show 3^12*e j=1+64*(1042816523327+22876792454961*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨?_,?_,?_,?_,?_,?_,m⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=2 ∧ (s j+1)%3=1 ∧ (s j+1)%8192=5451 := by unfold s; omega
  refine ⟨⟨2,5486829851987+120367356051456*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=2 ∧ (r j+1)%3=1 ∧ (r j+1)%8192=8183 := by unfold r; omega
  refine ⟨⟨3,2057561194495+45137758519296*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem XW (j : Nat) : Path (X (w (t j))) 27 (3086341791743+67706637778944*j) 14 377072314 "EOOEOOEOOEOEEEOEEEEOOOOOOEE" := by
  have base : Path 86607666309110 27 3086341791743 14 377072314 "EOOEOOEOOEOEEEOEEEEOOOOOOEE" := by unfold Path; decide +kernel
  rw [show X (w (t j))=86607666309110+2^27*(14155776*j) by unfold X w t; omega,
      show 3086341791743+67706637778944*j=3086341791743+3^14*(14155776*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 6 (3086341791743+67706637778944*j) 1 32 "EEEEEO" := by
  have base : Path 65841958223840 6 3086341791743 1 32 "EEEEEO" := by unfold Path; decide +kernel
  rw [show X (s j)=65841958223840+2^6*(22568879259648*j) by unfold X s; omega,
      show 3086341791743+67706637778944*j=3086341791743+3^1*(22568879259648*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 8 (20832807094262+457019805007872*j) 2 14 "EOEOEEEE" := by
  have base : Path 592577624014562 8 20832807094262 2 14 "EOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (s j)=592577624014562+2^8*(50779978334208*j) by unfold Y s; omega,
      show 20832807094262+457019805007872*j=20832807094262+3^2*(50779978334208*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 6 (20832807094262+457019805007872*j) 3 116 "EEOEOO" := by
  have base : Path 49381468667876 6 20832807094262 3 116 "EEOEOO" := by unfold Path; decide +kernel
  rw [show X (r j)=49381468667876+2^6*(16926659444736*j) by unfold X r; omega,
      show 20832807094262+457019805007872*j=20832807094262+3^3*(16926659444736*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 13 (13183260739337+289207845356544*j) 5 3406 "EOOEEEOEEOOEE" := by
  have base : Path 444433218010886 13 13183260739337 5 3406 "EOOEEEOEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (r j)=444433218010886+2^13*(1190155742208*j) by unfold Y r; omega,
      show 13183260739337+289207845356544*j=13183260739337+3^5*(1190155742208*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 36 (13183260739337+289207845356544*j) 19 634830461768 "EEEOEEEEOOOEEOEOOEOOEOOEOEOOEOOEOOEO" := by
  have base : Path 779468996781992 36 13183260739337 19 634830461768 "EEEOEEEEOOOEEOEOOEOOEOOEOEOOEOOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=779468996781992+2^36*(248832*j) by unfold Y w t; omega,
      show 13183260739337+289207845356544*j=13183260739337+3^19*(248832*j) by omega]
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
end Phase12_1
namespace Phase12_3
def t (j : Nat) := 3115592300+8589934592*j
def s (j : Nat) := 172279791868413+474989023199232*j
def r (j : Nat) := 34494864332539+95105071448064*j
def d (j : Nat) := 1663525479+4586471424*j
def e (j : Nat) := 2997726929+8264970432*j
theorem producer (j : Nat) : Guard (t j) 12 3 (d j) (e j) := by
  have m : (3^12*e j)%64=1 := by
    rw [show 3^12*e j=1+64*(24892421826167+68630377364883*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨?_,?_,?_,?_,?_,?_,m⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=1 ∧ (s j+1)%3=1 ∧ (s j+1)%8192=6654 := by unfold s; omega
  refine ⟨⟨0,172279791868415+474989023199232*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,res,_⟩)
    · omega
    · have q : 81*a+25=32*(4^k*c) := by rw [← Nat.mul_assoc]; exact res
      unfold s at f
      omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=3 ∧ (r j+1)%3=2 ∧ (r j+1)%8192=5884 := by unfold r; omega
  refine ⟨⟨0,34494864332541+95105071448064*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem XW (j : Nat) : Path (X (w (t j))) 2 (516839375605241+1424967069597696*j) 1 2 "EO" := by
  have base : Path 689119167473654 2 516839375605241 1 2 "EO" := by unfold Path; decide +kernel
  rw [show X (w (t j))=689119167473654+2^2*(474989023199232*j) by unfold X w t; omega,
      show 516839375605241+1424967069597696*j=516839375605241+3^1*(474989023199232*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 0 (516839375605241+1424967069597696*j) 0 0 "" := by
  have base : Path 516839375605241 0 516839375605241 0 0 "" := by unfold Path; decide +kernel
  rw [show X (s j)=516839375605241+2^0*(1424967069597696*j) by unfold X s; omega,
      show 516839375605241+1424967069597696*j=516839375605241+3^0*(1424967069597696*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 16 (155226889496429+427972821516288*j) 7 7967 "OOEEEOOOOOEEEEEE" := by
  have base : Path 4651554380447171 16 155226889496429 7 7967 "OOEEEOOOOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (s j)=4651554380447171+2^16*(195689447424*j) by unfold Y s; omega,
      show 155226889496429+427972821516288*j=155226889496429+3^7*(195689447424*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 1 (155226889496429+427972821516288*j) 1 1 "O" := by
  have base : Path 103484592997619 1 155226889496429 1 1 "O" := by unfold Path; decide +kernel
  rw [show X (r j)=103484592997619+2^1*(142657607172096*j) by unfold X r; omega,
      show 155226889496429+427972821516288*j=155226889496429+3^1*(142657607172096*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 25 (398278749218672+1098086037838128*j) 15 1777784593 "OEEOEEEEOEOEEOOOOOOOOOOEO" := by
  have base : Path 931361336978573 25 398278749218672 15 1777784593 "OEEOEEEEOEOEEOOOOOOOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (r j)=931361336978573+2^25*(76527504*j) by unfold Y r; omega,
      show 398278749218672+1098086037838128*j=398278749218672+3^15*(76527504*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 42 (398278749218672+1098086037838128*j) 24 234391718716760 "EEEOEEEEOOOEEOEOOEOOEOOEOEEEOOOOOOOOOOOOEE" := by
  have base : Path 6202072507262888 42 398278749218672 24 234391718716760 "EEEOEEEEOOOEEOEOOEOOEOOEOEEEOOOOOOOOOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=6202072507262888+2^42*(3888*j) by unfold Y w t; omega,
      show 398278749218672+1098086037838128*j=398278749218672+3^24*(3888*j) by omega]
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
end Phase12_3
end Base0LongSix
