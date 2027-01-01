import Base0Orders10To12
namespace Base0TwoSources32769
open CollatzCharacterBridge.CoberturaInverted Base0Orders10To12 Base0Regional574 Base0Variable620 Base0Early620 VecinosResiduals

def t (j : Nat) := 3761656942188+2^100*j
def v (j : Nat) := 13177652741545983+2^88*3^15*j
def s (j : Nat) := 1071009687379015+2^40*3^43*j
def r (j : Nat) := 25444259908962+2^14*3^56*j
def d (j : Nat) := 8033929426335+2187*2^90*j
def e (j : Nat) := 1608600188177+542086379860909058354552242176*j

theorem producer (j : Nat) : t j%1024=620 ∧ B (t j)+1=2^10*d j ∧ d j%2=1 ∧
    sigma (G 10 (d j))=3 ∧ pivotIndex 10 (d j)=v j ∧ v j+1=8192*e j ∧
    e j%2=1 ∧ (3^12*e j)%65536=32769 := by
  have m : (3^12*e j)%65536=32769 := by
    rw [show 3^12*e j=32769+65536*(13044373971633+4395857662958700117202783174656*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,m⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,v,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)

theorem prices (j : Nat) : r j<s j ∧ s j<v j ∧ v j<w (t j) := by unfold r s v w t; omega

theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=2 ∧ (r j+1)%3=1 ∧ (r j+1)%8192=3427 := by unfold r; omega
  refine ⟨⟨2,6361064977241+2143631904880068760426543190016*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega

theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=3 ∧ (s j+1)%3=2 ∧ (s j+1)%8192=7240 := by unfold s; omega
  refine ⟨⟨0,1071009687379017+360922352548780819831648841367552*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega

set_option maxRecDepth 8192 in
theorem Xv (j : Nat) : Path (X (v j)) 48 (3213029062137047+1082767057646342459494946524102656*j) 28 307045238447921 "OOOOOOOOOOOOOEEEOEOEOEOEOEOEEEOEOEEOEOEOEOOOEOEE" := by
  have base : Path 39532958224637951 48 3213029062137047 28 307045238447921 "OOOOOOOOOOOOOEEEOEOEOEOEOEOEEEOEOEEOEOEOEOOOEOEE" := by unfold Path; decide +kernel
  rw [show X (v j)=39532958224637951+2^48*(47330370277129322496*j) by unfold X v; omega,
      show 3213029062137047+1082767057646342459494946524102656*j=3213029062137047+3^28*(47330370277129322496*j) by omega]
  exact liftPath base _

set_option maxRecDepth 8192 in
theorem Xs (j : Nat) : Path (X (s j)) 0 (3213029062137047+1082767057646342459494946524102656*j) 0 0 "" := by
  have base : Path 3213029062137047 0 3213029062137047 0 0 "" := by unfold Path; decide +kernel
  rw [show X (s j)=3213029062137047+2^0*(1082767057646342459494946524102656*j) by unfold X s; omega,
      show 3213029062137047+1082767057646342459494946524102656*j=3213029062137047+3^0*(1082767057646342459494946524102656*j) by omega]
  exact liftPath base _

set_option maxRecDepth 8192 in
theorem Ys (j : Nat) : Path (Y (s j)) 26 (76332779726888+25723582858560825125118518280192*j) 11 160396757 "OEOEEOEOEOEEOEEEOEEEEOOOEO" := by
  have base : Path 28917261559233425 26 76332779726888 11 160396757 "OEOEEOEOEOEEOEEEOEEEEOOOEO" := by unfold Path; decide +kernel
  rw [show Y (s j)=28917261559233425+2^26*(145210378152386577955700736*j) by unfold Y s; omega,
      show 76332779726888+25723582858560825125118518280192*j=76332779726888+3^11*(145210378152386577955700736*j) by omega]
  exact liftPath base _

set_option maxRecDepth 8192 in
theorem Xr (j : Nat) : Path (X (r j)) 0 (76332779726888+25723582858560825125118518280192*j) 0 0 "" := by
  have base : Path 76332779726888 0 76332779726888 0 0 "" := by unfold Path; decide +kernel
  rw [show X (r j)=76332779726888+2^0*(25723582858560825125118518280192*j) by unfold X r; omega,
      show 76332779726888+25723582858560825125118518280192*j=76332779726888+3^0*(25723582858560825125118518280192*j) by omega]
  exact liftPath base _

set_option maxRecDepth 8192 in
theorem Yr (j : Nat) : Path (Y (r j)) 6 (32202891447281+10852136518455348099659374899456*j) 1 2 "EOEEEE" := by
  have base : Path 686995017541994 6 32202891447281 1 2 "EOEEEE" := by unfold Path; decide +kernel
  rw [show Y (r j)=686995017541994+2^6*(3617378839485116033219791633152*j) by unfold Y r; omega,
      show 32202891447281+10852136518455348099659374899456*j=32202891447281+3^1*(3617378839485116033219791633152*j) by omega]
  exact liftPath base _

set_option maxRecDepth 8192 in
theorem Yv (j : Nat) : Path (Y (v j)) 80 (32202891447281+10852136518455348099659374899456*j) 42 1385793935271250572722207 "OEOOEOOEOOEOOOOOEEOEOOEOOEOOOEOEEOOOEEEEOEOEEEEEEOOEOEOOEOEEEOEOEOOEOOEOEOEEOEEO" := by
  have base : Path 355796624021741561 80 32202891447281 42 1385793935271250572722207 "OEOOEOOEOOEOOOOOEEOEOOEOOEOOOEOEEOOOEEEEOEOEEEEEEOOEOEOOEOEEEOEOEOOEOOEOEOEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (v j)=355796624021741561+2^80*(99179645184*j) by unfold Y v; omega,
      show 32202891447281+10852136518455348099659374899456*j=32202891447281+3^42*(99179645184*j) by omega]
  exact liftPath base _

theorem pivot (j : Nat) (ps : Transfer (s j)) (pr : Transfer (r j)) : Transfer (v j) := by
  intro hx
  have a := (converges_shift _ 48).mpr hx
  rw [(Xv j).1,← (Xs j).1] at a
  have b := (converges_shift _ 26).mpr (ps a)
  rw [(Ys j).1,← (Xr j).1] at b
  have c := (converges_shift _ 6).mpr (pr b)
  rw [(Yr j).1,← (Yv j).1] at c
  exact (converges_shift _ 80).mp c

theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨phase,en,od,_,eq,_⟩ := producer j
  obtain ⟨_,xv,yv,_,_⟩ := labels (t j) 10 (d j) (by decide) (by decide) en od
  obtain ⟨l,rCut⟩ := cut (t j) 10 (d j) (by decide) en od
  rw [← xv,eq] at l
  rw [← yv,eq] at rCut
  obtain ⟨lt,rank,elig⟩ := aBase (t j) 10 (d j) phase (by decide) (by decide) en od
  obtain ⟨rs,sv,vw⟩ := prices j
  have sw := Nat.lt_trans sv vw
  have pv := pivot j (ih _ sw (sBase j).1 (sBase j).2)
    (ih _ (Nat.lt_trans rs sw) (rBase j).1 (rBase j).2)
  intro hx
  have c := (converges_shift _ 25).mpr hx
  rw [l] at c
  have cv := pv c
  rw [← rCut] at cv
  have cy := ih _ lt rank elig ((converges_shift _ 12).mp cv)
  apply (converges_shift _ 13).mp
  rw [(py _).1]; exact cy
end Base0TwoSources32769
