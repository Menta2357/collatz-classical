import Base0Orders10To12
namespace Base0DirectL14
open CollatzCharacterBridge.CoberturaInverted Base0Orders10To12 Base0Regional574 Base0Variable620 Base0Early620 VecinosResiduals

def t (j : Nat) := 1012877872748+2^103*j
def W (j : Nat) := w (t j)
def s (j : Nat) := 14952356376986874+2^101*3^10*j
def r (j : Nat) := 3368078963106910+2^83*3^20*j
theorem historical (j : Nat) : W j=74677459802028028+2^116*3^2*j := by unfold W w t; omega
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
def d (j : Nat) := 2163246003615+21658998927337013289635077423104*j
def e (j : Nat) := 433137726737+4336691038887272466836417937408*j
theorem producer (j : Nat) : t j%1024=620 ∧ B (t j)+1=2^10*d j ∧ d j%2=1 ∧
    sigma (G 10 (d j))=3 ∧ pivotIndex 10 (d j)+1=8192*e j ∧
    e j%2=1 ∧ (3^12*e j)%32768=16385 := by
  have m : (3^12*e j)%32768=16385 := by
    rw [show 3^12*e j=16385+32768*(7024754230799+70333722607339201875244530794496*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨?_,?_,?_,?_,?_,?_,m⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)

theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=2 ∧ (s j+1)%3=1 ∧ (s j+1)%8192=1275 := by unfold s; omega
  refine ⟨⟨2,3738089094246719+37426750146438358964489413787123712*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega

theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=2 ∧ (r j+1)%3=2 ∧ (r j+1)%8192=1119 := by unfold r; omega
  refine ⟨⟨5,105252467597091+1053815922449607209441249558790144*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega

set_option maxRecDepth 16384 in
theorem XW (j : Nat) : Path (X (W j)) 15 (44857069130960624+449121001757260307573872965445484544*j) 8 38986 "EOOEOOEOOEOEEEO" := by
  have base : Path 224032379406084086 15 44857069130960624 8 38986 "EOOEOOEOOEOEEEO" := by unfold Path; decide +kernel
  rw [show X (W j)=224032379406084086+2^15*(68453132412324387680821973090304*j) by unfold X W w t; omega,
      show 44857069130960624+449121001757260307573872965445484544*j=44857069130960624+3^8*(68453132412324387680821973090304*j) by omega]
  exact liftPath base _

set_option maxRecDepth 16384 in
theorem Xs (j : Nat) : Path (X (s j)) 0 (44857069130960624+449121001757260307573872965445484544*j) 0 0 "" := by
  have base : Path 44857069130960624 0 44857069130960624 0 0 "" := by unfold Path; decide +kernel
  rw [show X (s j)=44857069130960624+2^0*(449121001757260307573872965445484544*j) by unfold X s; omega,
      show 44857069130960624+449121001757260307573872965445484544*j=44857069130960624+3^0*(449121001757260307573872965445484544*j) by omega]
  exact liftPath base _

set_option maxRecDepth 16384 in
theorem Ys (j : Nat) : Path (Y (s j)) 18 (10104236889320732+101166328555162292106359957643853824*j) 8 69710 "EOEOOEOEOOEOEEEOEE" := by
  have base : Path 403713622178645618 18 10104236889320732 8 69710 "EOEOOEOEOOEOEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (s j)=403713622178645618+2^18*(15419345916043635437640597110784*j) by unfold Y s; omega,
      show 10104236889320732+101166328555162292106359957643853824*j=10104236889320732+3^8*(15419345916043635437640597110784*j) by omega]
  exact liftPath base _

set_option maxRecDepth 16384 in
theorem Xr (j : Nat) : Path (X (r j)) 0 (10104236889320732+101166328555162292106359957643853824*j) 0 0 "" := by
  have base : Path 10104236889320732 0 10104236889320732 0 0 "" := by unfold Path; decide +kernel
  rw [show X (r j)=10104236889320732+2^0*(101166328555162292106359957643853824*j) by unfold X r; omega,
      show 10104236889320732+101166328555162292106359957643853824*j=10104236889320732+3^0*(101166328555162292106359957643853824*j) by omega]
  exact liftPath base _

set_option maxRecDepth 16384 in
theorem Yr (j : Nat) : Path (Y (r j)) 83 (4233921617+42391158275216203514294433201*j) 37 14985403843875978077390566 "EOOOOOOOOEOEEEEOEEOOOEOEEEOOEEOEEEEEOEOEEOOOEEOEEEEEEOOOEEOEEOEOEEEOEEOEEOOEEOOOOEE" := by
  have base : Path 90938132003886590 83 4233921617 37 14985403843875978077390566 "EOOOOOOOOEOEEEEOEEOOOEOEEEOOEEOEEEEEOEOEEOOOEEOEEEEEEOOOEEOEEOEOEEEOEEOEEOOEEOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (r j)=90938132003886590+2^83*(94143178827*j) by unfold Y r; omega,
      show 4233921617+42391158275216203514294433201*j=4233921617+3^37*(94143178827*j) by omega]
  exact liftPath base _

set_option maxRecDepth 16384 in
theorem YW (j : Nat) : Path (Y (W j)) 116 (4233921617+42391158275216203514294433201*j) 55 128723666569447006393076637573838280 "EEEOEEEEOOOEEOEOOEOOEOOOOEEOEOOEOOEOOEEEOEEOEEEEEEEEOOOOOEOEOOOEOEEEOOEEOOOOEOEOEEEEOOOOOEOOOOEEEEEEEEOEEOEOEEEEOOEO" := by
  have base : Path 2016291414654756776 116 4233921617 55 128723666569447006393076637573838280 "EEEOEEEEOOOEEOEOOEOOEOOOOEEOEOOEOOEOOEEEOEEOEEEEEEEEOOOOOEOEOOOEOEEEOOEEOOOOEOEOEEEEOOOOOEOOOOEEEEEEEEOEEOEOEEEEOOEO" := by unfold Path; decide +kernel
  rw [show Y (W j)=2016291414654756776+2^116*(243*j) by unfold Y W w t; omega,
      show 4233921617+42391158275216203514294433201*j=4233921617+3^55*(243*j) by omega]
  exact liftPath base _

theorem direct (j : Nat) (ps : Transfer (s j)) (pr : Transfer (r j)) : Transfer (W j) := by
  intro hx
  have a := (converges_shift _ 15).mpr hx
  rw [(XW j).1,← (Xs j).1] at a
  have b := (converges_shift _ 18).mpr (ps a)
  rw [(Ys j).1,← (Xr j).1] at b
  have c := (converges_shift _ 83).mpr (pr b)
  rw [(Yr j).1,← (YW j).1] at c
  exact (converges_shift _ 116).mp c

theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨rs,sw⟩ := prices j
  exact direct j (ih _ sw (sBase j).1 (sBase j).2)
    (ih _ (Nat.lt_trans rs sw) (rBase j).1 (rBase j).2)
end Base0DirectL14

