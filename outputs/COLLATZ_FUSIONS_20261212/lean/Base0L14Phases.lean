import Base0WholeL14
namespace Base0L14Phases
open CollatzCharacterBridge.CoberturaInverted Base0Orders10To12 Base0Regional574 Base0Variable620 Base0Early620 VecinosResiduals
def Guard (t h p d e : Nat) : Prop :=
  t%1024=620 ∧ B t+1=2^h*d ∧ d%2=1 ∧ sigma (G h d)=p ∧
  pivotIndex h d+1=8192*e ∧ e%2=1 ∧ (3^12*e)%32768=16385

namespace Phase10_1
def t (j : Nat) := 212179859052+1099511627776*j
def s (j : Nat) := 3964256594821114+20542695432781824*j
def r (j : Nat) := 2381239702022218+12339534735212544*j
def d (j : Nat) := 453161476317+2348273369088*j
def e (j : Nat) := 30244877585+156728328192*j
theorem producer (j : Nat) : Guard (t j) 10 1 (d j) (e j) := by
  have m : (3^12*e j)%32768=16385 := by
    rw [show 3^12*e j=16385+32768*(490520263325+2541865828329*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨?_,?_,?_,?_,?_,?_,m⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=2 ∧ (s j+1)%3=2 ∧ (s j+1)%8192=8187 := by unfold s; omega
  refine ⟨⟨2,991064148705279+5135673858195456*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=2 ∧ (r j+1)%3=2 ∧ (r j+1)%8192=2123 := by unfold r; omega
  refine ⟨⟨2,595309925505555+3084883683803136*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem XW (j : Nat) : Path (X (w (t j))) 23 (2973192446115836+15407021574586368*j) 12 37236586 "EOOEOOEOOEOEEEOEEEEOOOO" := by
  have base : Path 46930789944748022 23 2973192446115836 12 37236586 "EOOEOOEOOEOEEEOEEEEOOOO" := by unfold Path; decide +kernel
  rw [show X (w (t j))=46930789944748022+2^23*(28991029248*j) by unfold X w t; omega,
      show 2973192446115836+15407021574586368*j=2973192446115836+3^12*(28991029248*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 2 (2973192446115836+15407021574586368*j) 0 0 "EE" := by
  have base : Path 11892769784463344 2 2973192446115836 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (s j)=11892769784463344+2^2*(15407021574586368*j) by unfold X s; omega,
      show 2973192446115836+15407021574586368*j=2973192446115836+3^0*(15407021574586368*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 17 (1785929776516664+9254651051409408*j) 7 179482 "EOEOOEOEEEOEEEEOO" := by
  have base : Path 107034928060170098 17 1785929776516664 7 179482 "EOEOOEOEEEOEEEEOO" := by unfold Path; decide +kernel
  rw [show Y (s j)=107034928060170098+2^17*(4231664861184*j) by unfold Y s; omega,
      show 1785929776516664+9254651051409408*j=1785929776516664+3^7*(4231664861184*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 2 (1785929776516664+9254651051409408*j) 0 0 "EE" := by
  have base : Path 7143719106066656 2 1785929776516664 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (r j)=7143719106066656+2^2*(9254651051409408*j) by unfold X r; omega,
      show 1785929776516664+9254651051409408*j=1785929776516664+3^0*(9254651051409408*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 8 (2260317373403903+11712917736940032*j) 2 14 "EOEOEEEE" := by
  have base : Path 64293471954599906 8 2260317373403903 2 14 "EOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (r j)=64293471954599906+2^8*(1301435304104448*j) by unfold Y r; omega,
      show 2260317373403903+11712917736940032*j=2260317373403903+3^2*(1301435304104448*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 44 (2260317373403903+11712917736940032*j) 23 92609374626248 "EEEOEEEEOOOEEOEOOEOOEOOOEEOEOOEOOEOOEOEEOEOO" := by
  have base : Path 422377109502732200 44 2260317373403903 23 92609374626248 "EEEOEEEEOOOEEOEOOEOOEOOOEEOEOOEOOEOOEOEEOEOO" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=422377109502732200+2^44*(124416*j) by unfold Y w t; omega,
      show 2260317373403903+11712917736940032*j=2260317373403903+3^23*(124416*j) by omega]
  exact liftPath base _
theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨rs,sw⟩ := prices j
  have ps := ih _ sw (sBase j).1 (sBase j).2
  have pr := ih _ (Nat.lt_trans rs sw) (rBase j).1 (rBase j).2
  intro hx
  have a := (converges_shift _ 23).mpr hx
  rw [(XW j).1,← (Xs j).1] at a
  have b := (converges_shift _ 17).mpr (ps ((converges_shift _ 2).mp a))
  rw [(Ys j).1,← (Xr j).1] at b
  have c := (converges_shift _ 8).mpr (pr ((converges_shift _ 2).mp b))
  rw [(Yr j).1,← (YW j).1] at c
  exact (converges_shift _ 44).mp c
end Phase10_1

namespace Phase11_1
def t (j : Nat) := 1712040493676+2199023255552*j
def s (j : Nat) := 31986861750004390+41085390865563648*j
def r (j : Nat) := 16211633487018666+20822964865671168*j
def d (j : Nat) := 1828238554527+2348273369088*j
def e (j : Nat) := 366060582161+470184984576*j
theorem producer (j : Nat) : Guard (t j) 11 1 (d j) (e j) := by
  have m : (3^12*e j)%32768=16385 := by
    rw [show 3^12*e j=16385+32768*(5936877497687+7625597484987*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨?_,?_,?_,?_,?_,?_,m⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=2 ∧ (s j+1)%3=2 ∧ (s j+1)%8192=2727 := by unfold s; omega
  refine ⟨⟨3,3998357718750549+5135673858195456*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=2 ∧ (r j+1)%3=1 ∧ (r j+1)%8192=6827 := by unfold r; omega
  refine ⟨⟨2,4052908371754667+5205741216417792*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem XW (j : Nat) : Path (X (w (t j))) 23 (23990146312503293+30814043149172736*j) 12 37236586 "EOOEOOEOOEOEEEOEEEEOOOO" := by
  have base : Path 378675964553422838 23 23990146312503293 12 37236586 "EOOEOOEOOEOEEEOEEEEOOOO" := by unfold Path; decide +kernel
  rw [show X (w (t j))=378675964553422838+2^23*(57982058496*j) by unfold X w t; omega,
      show 23990146312503293+30814043149172736*j=23990146312503293+3^12*(57982058496*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 2 (23990146312503293+30814043149172736*j) 0 0 "EE" := by
  have base : Path 95960585250013172 2 23990146312503293 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (s j)=95960585250013172+2^2*(30814043149172736*j) by unfold X s; omega,
      show 23990146312503293+30814043149172736*j=23990146312503293+3^0*(30814043149172736*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 20 (48634900461056000+62468894597013504*j) 10 5997050 "EOOEOEEEOEEEEOOOOOEO" := by
  have base : Path 863645267250118550 20 48634900461056000 10 5997050 "EOOEOEEEOEEEEOOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (s j)=863645267250118550+2^20*(1057916215296*j) by unfold Y s; omega,
      show 48634900461056000+62468894597013504*j=48634900461056000+3^10*(1057916215296*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 0 (48634900461056000+62468894597013504*j) 0 0 "" := by
  have base : Path 48634900461056000 0 48634900461056000 0 0 "" := by unfold Path; decide +kernel
  rw [show X (r j)=48634900461056000+2^0*(62468894597013504*j) by unfold X r; omega,
      show 48634900461056000+62468894597013504*j=48634900461056000+3^0*(62468894597013504*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 0 (437714104149504002+562220051373121536*j) 0 0 "" := by
  have base : Path 437714104149504002 0 437714104149504002 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (r j)=437714104149504002+2^0*(562220051373121536*j) by unfold Y r; omega,
      show 437714104149504002+562220051373121536*j=437714104149504002+3^0*(562220051373121536*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 41 (437714104149504002+562220051373121536*j) 24 297354177668440 "EEEOEEEEOOOEEOEOOEOOEOOEEEEOOOOOOOOOOOOEO" := by
  have base : Path 3408083680980805544 41 437714104149504002 24 297354177668440 "EEEOEEEEOOOEEOEOOEOOEOOEEEEOOOOOOOOOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=3408083680980805544+2^41*(1990656*j) by unfold Y w t; omega,
      show 437714104149504002+562220051373121536*j=437714104149504002+3^24*(1990656*j) by omega]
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
def t (j : Nat) := 779823665772+2199023255552*j
def s (j : Nat) := 14569814136163894+41085390865563648*j
def r (j : Nat) := 1024440056449023+2888816545234944*j
def d (j : Nat) := 832751150901+2348273369088*j
def e (j : Nat) := 500214871313+1410554953728*j
theorem producer (j : Nat) : Guard (t j) 11 3 (d j) (e j) := by
  have m : (3^12*e j)%32768=16385 := by
    rw [show 3^12*e j=16385+32768*(8112630963911+22876792454961*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨?_,?_,?_,?_,?_,?_,m⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=2 ∧ (s j+1)%3=2 ∧ (s j+1)%8192=3639 := by unfold s; omega
  refine ⟨⟨3,1821226767020487+5135673858195456*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=3 ∧ (r j+1)%3=1 ∧ (r j+1)%8192=2048 := by unfold r; omega
  refine ⟨⟨0,1024440056449025+2888816545234944*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem XW (j : Nat) : Path (X (w (t j))) 23 (10927360602122921+30814043149172736*j) 12 37236586 "EOOEOOEOOEOEEEOEEEEOOOO" := by
  have base : Path 172484517690304502 23 10927360602122921 12 37236586 "EOOEOOEOOEOEEEOEEEEOOOO" := by unfold Path; decide +kernel
  rw [show X (w (t j))=172484517690304502+2^23*(57982058496*j) by unfold X w t; omega,
      show 10927360602122921+30814043149172736*j=10927360602122921+3^12*(57982058496*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 2 (10927360602122921+30814043149172736*j) 0 0 "EE" := by
  have base : Path 43709442408491684 2 10927360602122921 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (s j)=43709442408491684+2^2*(30814043149172736*j) by unfold X s; omega,
      show 10927360602122921+30814043149172736*j=10927360602122921+3^0*(30814043149172736*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 9 (6914970381030911+19499511680335872*j) 2 10 "EOOEEEEEE" := by
  have base : Path 393384981676425158 9 6914970381030911 2 10 "EOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (s j)=393384981676425158+2^9*(2166612408926208*j) by unfold Y s; omega,
      show 6914970381030911+19499511680335872*j=6914970381030911+3^2*(2166612408926208*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 2 (6914970381030911+19499511680335872*j) 2 5 "OO" := by
  have base : Path 3073320169347071 2 6914970381030911 2 5 "OO" := by unfold Path; decide +kernel
  rw [show X (r j)=3073320169347071+2^2*(2166612408926208*j) by unfold X r; omega,
      show 6914970381030911+19499511680335872*j=6914970381030911+3^2*(2166612408926208*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 17 (4153667053522688+11712917736940032*j) 9 135733 "OEOOEOOEOOEEEOEEO" := by
  have base : Path 27659881524123641 17 4153667053522688 9 135733 "OEOOEOOEOOEEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (r j)=27659881524123641+2^17*(595077871104*j) by unfold Y r; omega,
      show 4153667053522688+11712917736940032*j=4153667053522688+3^9*(595077871104*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 45 (4153667053522688+11712917736940032*j) 23 80919354450376 "EEEOEEEEOOOEEOEOOEOOEOOEEOEEOOOOOOOOOOOEEEEEE" := by
  have base : Path 1552360659212740520 45 4153667053522688 23 80919354450376 "EEEOEEEEOOOEEOEOOEOOEOOEEOEEOOOOOOOOOOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=1552360659212740520+2^45*(124416*j) by unfold Y w t; omega,
      show 4153667053522688+11712917736940032*j=4153667053522688+3^23*(124416*j) by omega]
  exact liftPath base _
theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨rs,sw⟩ := prices j
  have ps := ih _ sw (sBase j).1 (sBase j).2
  have pr := ih _ (Nat.lt_trans rs sw) (rBase j).1 (rBase j).2
  intro hx
  have a := (converges_shift _ 23).mpr hx
  rw [(XW j).1,← (Xs j).1] at a
  have b := (converges_shift _ 9).mpr (ps ((converges_shift _ 2).mp a))
  rw [(Ys j).1,← (Xr j).1] at b
  have c := (converges_shift _ 17).mpr (pr ((converges_shift _ 2).mp b))
  rw [(Yr j).1,← (YW j).1] at c
  exact (converges_shift _ 45).mp c
end Phase11_3

namespace Phase12_1
def t (j : Nat) := 1245932079724+4398046511104*j
def s (j : Nat) := 18392760843918330+64925062108545024*j
def r (j : Nat) := 2949491308882374+10411482432835584*j
def d (j : Nat) := 665247426357+2348273369088*j
def e (j : Nat) := 399599154449+1410554953728*j
theorem producer (j : Nat) : Guard (t j) 12 1 (d j) (e j) := by
  have m : (3^12*e j)%32768=16385 := by
    rw [show 3^12*e j=16385+32768*(6480815864243+22876792454961*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨?_,?_,?_,?_,?_,?_,m⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=2 ∧ (s j+1)%3=1 ∧ (s j+1)%8192=7163 := by unfold s; omega
  refine ⟨⟨2,4598190210979583+16231265527136256*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=2 ∧ (r j+1)%3=1 ∧ (r j+1)%4096=2503 := by unfold r; omega
  refine ⟨⟨3,368686413610297+1301435304104448*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem XW (j : Nat) : Path (X (w (t j))) 15 (55178282531754992+194775186325635072*j) 8 38986 "EOOEOOEOOEOEEEO" := by
  have base : Path 275580241121863670 15 55178282531754992 8 38986 "EOOEOOEOOEOEEEO" := by unfold Path; decide +kernel
  rw [show X (w (t j))=275580241121863670+2^15*(29686813949952*j) by unfold X w t; omega,
      show 55178282531754992+194775186325635072*j=55178282531754992+3^8*(29686813949952*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 0 (55178282531754992+194775186325635072*j) 0 0 "" := by
  have base : Path 55178282531754992 0 55178282531754992 0 0 "" := by unfold Path; decide +kernel
  rw [show X (s j)=55178282531754992+2^0*(194775186325635072*j) by unfold X s; omega,
      show 55178282531754992+194775186325635072*j=55178282531754992+3^0*(194775186325635072*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 28 (8848473926647124+31234447298506752*j) 14 491481374 "EOEOOEOEEEEOEOOEOOEOOEOOEEEO" := by
  have base : Path 496604542785794930 28 8848473926647124 14 491481374 "EOEOOEOEEEEOEOOEOOEOOEOOEEEO" := by unfold Path; decide +kernel
  rw [show Y (s j)=496604542785794930+2^28*(6530347008*j) by unfold Y s; omega,
      show 8848473926647124+31234447298506752*j=8848473926647124+3^14*(6530347008*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 0 (8848473926647124+31234447298506752*j) 0 0 "" := by
  have base : Path 8848473926647124 0 8848473926647124 0 0 "" := by unfold Path; decide +kernel
  rw [show X (r j)=8848473926647124+2^0*(31234447298506752*j) by unfold X r; omega,
      show 8848473926647124+31234447298506752*j=8848473926647124+3^0*(31234447298506752*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 0 (79636265339824118+281110025686560768*j) 0 0 "" := by
  have base : Path 79636265339824118 0 79636265339824118 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (r j)=79636265339824118+2^0*(281110025686560768*j) by unfold Y r; omega,
      show 79636265339824118+281110025686560768*j=79636265339824118+3^0*(281110025686560768*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 43 (79636265339824118+281110025686560768*j) 24 179896167032152 "EEEOEEEEOOOEEOEOOEOOEOOEOEOOEOOEOOEOOEOOOEO" := by
  have base : Path 2480222170096773032 43 79636265339824118 24 179896167032152 "EEEOEEEEOOOEEOEOOEOOEOOEOEOOEOOEOOEOOEOOOEO" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=2480222170096773032+2^43*(995328*j) by unfold Y w t; omega,
      show 79636265339824118+281110025686560768*j=79636265339824118+3^24*(995328*j) by omega]
  exact liftPath base _
theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨rs,sw⟩ := prices j
  have ps := ih _ sw (sBase j).1 (sBase j).2
  have pr := ih _ (Nat.lt_trans rs sw) (rBase j).1 (rBase j).2
  intro hx
  have a := (converges_shift _ 15).mpr hx
  rw [(XW j).1,← (Xs j).1] at a
  have b := (converges_shift _ 28).mpr (ps ((converges_shift _ 0).mp a))
  rw [(Ys j).1,← (Xr j).1] at b
  have c := (converges_shift _ 0).mpr (pr ((converges_shift _ 0).mp b))
  rw [(Yr j).1,← (YW j).1] at c
  exact (converges_shift _ 43).mp c
end Phase12_1

namespace Phase12_3
def t (j : Nat) := 2090469698156+4398046511104*j
def s (j : Nat) := 30860036301616122+64925062108545024*j
def r (j : Nat) := 8238635179642878+17332899271409664*j
def d (j : Nat) := 1116176081511+2348273369088*j
def e (j : Nat) := 2011385541905+4231664861184*j
theorem producer (j : Nat) : Guard (t j) 12 3 (d j) (e j) := by
  have m : (3^12*e j)%32768=16385 := by
    rw [show 3^12*e j=16385+32768*(32621238518540+68630377364883*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨?_,?_,?_,?_,?_,?_,m⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=2 ∧ (s j+1)%3=1 ∧ (s j+1)%8192=5115 := by unfold s; omega
  refine ⟨⟨2,7715009075404031+16231265527136256*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=2 ∧ (r j+1)%3=1 ∧ (r j+1)%8192=4095 := by unfold r; omega
  refine ⟨⟨12,2011385541905+4231664861184*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega
theorem XW (j : Nat) : Path (X (w (t j))) 15 (92580108904848368+194775186325635072*j) 8 38986 "EOOEOOEOOEOEEEO" := by
  have base : Path 462378449717127158 15 92580108904848368 8 38986 "EOOEOOEOOEOEEEO" := by unfold Path; decide +kernel
  rw [show X (w (t j))=462378449717127158+2^15*(29686813949952*j) by unfold X w t; omega,
      show 92580108904848368+194775186325635072*j=92580108904848368+3^8*(29686813949952*j) by omega]
  exact liftPath base _
theorem Xs (j : Nat) : Path (X (s j)) 0 (92580108904848368+194775186325635072*j) 0 0 "" := by
  have base : Path 92580108904848368 0 92580108904848368 0 0 "" := by unfold Path; decide +kernel
  rw [show X (s j)=92580108904848368+2^0*(194775186325635072*j) by unfold X s; omega,
      show 92580108904848368+194775186325635072*j=92580108904848368+3^0*(194775186325635072*j) by omega]
  exact liftPath base _
theorem Ys (j : Nat) : Path (Y (s j)) 13 (24715905538928636+51998697814228992*j) 5 4810 "EOEOOEOEEEEEO" := by
  have base : Path 833220980143635314 13 24715905538928636 5 4810 "EOEOOEOEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (s j)=833220980143635314+2^13*(213986410758144*j) by unfold Y s; omega,
      show 24715905538928636+51998697814228992*j=24715905538928636+3^5*(213986410758144*j) by omega]
  exact liftPath base _
theorem Xr (j : Nat) : Path (X (r j)) 0 (24715905538928636+51998697814228992*j) 0 0 "" := by
  have base : Path 24715905538928636 0 24715905538928636 0 0 "" := by unfold Path; decide +kernel
  rw [show X (r j)=24715905538928636+2^0*(51998697814228992*j) by unfold X r; omega,
      show 24715905538928636+51998697814228992*j=24715905538928636+3^0*(51998697814228992*j) by omega]
  exact liftPath base _
theorem Yr (j : Nat) : Path (Y (r j)) 20 (4175518530373184+8784688302705024*j) 9 665126 "EOOOOEOOOEEEEEEOEEEO" := by
  have base : Path 222443149850357726 20 4175518530373184 9 665126 "EOOOOEOOOEEEEEEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (r j)=222443149850357726+2^20*(446308403328*j) by unfold Y r; omega,
      show 4175518530373184+8784688302705024*j=4175518530373184+3^9*(446308403328*j) by omega]
  exact liftPath base _
theorem YW (j : Nat) : Path (Y (w (t j))) 48 (4175518530373184+8784688302705024*j) 24 234391718716760 "EEEOEEEEOOOEEOEOOEOOEOOEOEEEOOOOOOOOOOOOEEEEEEEE" := by
  have base : Path 4161406047454144424 48 4175518530373184 24 234391718716760 "EEEOEEEEOOOEEOEOOEOOEOOEOEEEOOOOOOOOOOOOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (w (t j))=4161406047454144424+2^48*(31104*j) by unfold Y w t; omega,
      show 4175518530373184+8784688302705024*j=4175518530373184+3^24*(31104*j) by omega]
  exact liftPath base _
theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨rs,sw⟩ := prices j
  have ps := ih _ sw (sBase j).1 (sBase j).2
  have pr := ih _ (Nat.lt_trans rs sw) (rBase j).1 (rBase j).2
  intro hx
  have a := (converges_shift _ 15).mpr hx
  rw [(XW j).1,← (Xs j).1] at a
  have b := (converges_shift _ 13).mpr (ps ((converges_shift _ 0).mp a))
  rw [(Ys j).1,← (Xr j).1] at b
  have c := (converges_shift _ 20).mpr (pr ((converges_shift _ 0).mp b))
  rw [(Yr j).1,← (YW j).1] at c
  exact (converges_shift _ 48).mp c
end Phase12_3
end Base0L14Phases
