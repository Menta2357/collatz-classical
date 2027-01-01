import Base0Orders10To12

namespace Base0Reserve67
open CollatzCharacterBridge.CoberturaInverted Base0Regional574 Base0Variable620 Base0Early620 Base0Orders10To12 VecinosResiduals

def t (j : Nat) := 3788396+2^84*j
def v (j : Nat) := 13271326719+2^72*3^15*j
def s (j : Nat) := 1053342+2^14*3^43*j
def d (j : Nat) := 8091039+2187*2^74*j

theorem entry (j : Nat) : t j%1024=620 ∧ B (t j)+1=2^10*d j ∧ d j%2=1 ∧
    sigma (G 10 (d j))=3 ∧ pivotIndex 10 (d j)=v j ∧
    v j+1=8192*((v j+1)/8192) ∧ ((v j+1)/8192)%512=67 := by
  unfold t B sigma pivotIndex J G v d
  simp only [Nat.reducePow,Nat.reduceSub,Nat.reduceMul]
  split <;> omega

theorem auxiliary (j : Nat) : s j<w (t j) ∧ LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=2 ∧ (s j+1)%3=1 ∧ (s j+1)%8192=4767 ∧ (s j+2)%64=32 := by
    unfold s; omega
  refine ⟨by unfold s w t; omega,⟨5,(s j+2)/32,by decide,by omega,by omega⟩,?_,?_,?_⟩
  · rintro ⟨m,e⟩; omega
  · rintro ⟨m,e⟩; omega
  · rintro (⟨b,k,c,e,_,_⟩ | ⟨b,k,c,e,_,_⟩) <;> omega

set_option maxRecDepth 8192 in
theorem Xv (j : Nat) : Path (X (v j)) 72 (421814+2153693963075557766310747*j) 35 5351709488500925151131 "OOOOOOOOOOOOOEOEEEEEEEOEEOEOEEEEEOOOEOOEOEEEEEEOOEOOOEEEEOEOOEOEEEOEEOEO" := by
  have base : Path 39813980159 72 421814 35 5351709488500925151131 "OOOOOOOOOOOOOEOEEEEEEEOEEOEOEEEEEOOOEOOEOEEEEEEOOEOOOEEEEOEOOEOEEEOEEOEO" := by unfold Path; decide +kernel
  rw [show X (v j)=39813980159+2^72*(43046721*j) by unfold X v; omega,
      show 421814+2153693963075557766310747*j=421814+3^35*(43046721*j) by omega]
  exact liftPath base _

set_option maxRecDepth 8192 in
theorem Xs (j : Nat) : Path (X (s j)) 14 (421814+2153693963075557766310747*j) 7 19340 "EEOOOEEOEOOOEE" := by
  have base : Path 3160028 14 421814 7 19340 "EEOOOEEOEOOOEE" := by unfold Path; decide +kernel
  rw [show X (s j)=3160028+2^14*(984770902183611232881*j) by unfold X s; omega,
      show 421814+2153693963075557766310747*j=421814+3^7*(984770902183611232881*j) by omega]
  exact liftPath base _

set_option maxRecDepth 8192 in
theorem Yv (j : Nat) : Path (Y (v j)) 66 (26996024+137836413636835697043887808*j) 33 39036077151441174677 "OEOOEOOEOOEOOOEOOOEOEEOEOEEOEOOEOEOOOOOOEOEEOEOOEEEEEEEOEEEOEEEEEO" := by
  have base : Path 358325821433 66 26996024 33 39036077151441174677 "OEOOEOOEOOEOOOEOOOEOEEOEOEEOEOOEOEOOOOOOEOEEOEOOEEEEEEEOEEEOEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (v j)=358325821433+2^66*(24794911296*j) by unfold Y v; omega,
      show 26996024+137836413636835697043887808*j=26996024+3^33*(24794911296*j) by omega]
  exact liftPath base _

set_option maxRecDepth 8192 in
theorem Ys (j : Nat) : Path (Y (s j)) 8 (26996024+137836413636835697043887808*j) 5 422 "EOOOOOEE" := by
  have base : Path 28440254 8 26996024 5 422 "EOOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (s j)=28440254+2^8*(567228039657760070139456*j) by unfold Y s; omega,
      show 26996024+137836413636835697043887808*j=26996024+3^5*(567228039657760070139456*j) by omega]
  exact liftPath base _

theorem pivotTransfer (j : Nat) (ps : Transfer (s j)) : Transfer (v j) := by
  intro hx
  have a := (converges_shift _ 72).mpr hx
  rw [(Xv j).1,← (Xs j).1] at a
  have b := (converges_shift _ 8).mpr (ps ((converges_shift _ 14).mp a))
  rw [(Ys j).1,← (Yv j).1] at b
  exact (converges_shift _ 66).mp b

theorem transfer (j : Nat) (ih : Base0Orders10To12.LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨phase,en,od,_,eq,_⟩ := entry j
  obtain ⟨ls,rs,es⟩ := auxiliary j
  have pv := pivotTransfer j (ih _ ls rs es)
  obtain ⟨_,xv,yv,_,_⟩ := labels (t j) 10 (d j) (by decide) (by decide) en od
  obtain ⟨la,ra,ea⟩ := aBase (t j) 10 (d j) phase (by decide) (by decide) en od
  obtain ⟨l,r⟩ := cut (t j) 10 (d j) (by decide) en od
  rw [← xv,eq] at l
  rw [← yv,eq] at r
  intro hx
  have c := (converges_shift _ 25).mpr hx
  rw [l] at c
  have cy := pv c
  rw [← r] at cy
  have ya := ih _ la ra ea ((converges_shift _ 12).mp cy)
  apply (converges_shift _ 13).mp
  rw [(py _).1]; exact ya
end Base0Reserve67
