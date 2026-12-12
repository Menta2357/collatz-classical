import Base0Orders10To12
namespace Base0WholeL14
open CollatzCharacterBridge.CoberturaInverted Base0Orders10To12 Base0Regional574 Base0Variable620 Base0Early620 VecinosResiduals

def t (j : Nat) := 1012877872748+2^40*j
def W (j : Nat) := w (t j)
def s (j : Nat) := 12616050693082678+2^33*3^13*j
def r (j : Nat) := 887066064357375+2^26*3^15*j
theorem historical (j : Nat) : W j=74677459802028028+2^53*3^2*j := by unfold W w t; omega
theorem prices (j : Nat) : r j<s j ∧ s j<w (t j) := by unfold r s w t; omega
def d (j : Nat) := 2163246003615+2348273369088*j
def e (j : Nat) := 433137726737+470184984576*j
theorem producer (j : Nat) : t j%1024=620 ∧ B (t j)+1=2^10*d j ∧ d j%2=1 ∧
    sigma (G 10 (d j))=3 ∧ pivotIndex 10 (d j)+1=8192*e j ∧
    e j%2=1 ∧ (3^12*e j)%32768=16385 := by
  have m : (3^12*e j)%32768=16385 := by
    rw [show 3^12*e j=16385+32768*(7024754230799+7625597484987*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨?_,?_,?_,?_,?_,?_,m⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)

theorem sBase (j : Nat) : LowRank (s j) ∧ Eligible0 (s j) := by
  have facts : s j%4=2 ∧ (s j+1)%3=2 ∧ (s j+1)%8192=3639 := by unfold s; omega
  refine ⟨⟨3,1577006336635335+1711891286065152*j,by decide,by omega,by unfold s; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega

theorem rBase (j : Nat) : LowRank (r j) ∧ Eligible0 (r j) := by
  have facts : r j%4=3 ∧ (r j+1)%3=1 ∧ (r j+1)%8192=2048 := by unfold r; omega
  refine ⟨⟨0,887066064357377+962938848411648*j,by decide,by omega,by unfold r; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨a,k,c,f,_,_⟩ | ⟨a,k,c,f,_,_⟩) <;> omega

theorem XW (j : Nat) : Path (X (W j)) 22 (9462038019812009+10271347716390912*j) 11 11014094 "EOOEOOEOOEOEEEOEEEEOOO" := by
  have base : Path 224032379406084086 22 9462038019812009 11 11014094 "EOOEOOEOOEOEEEOEEEEOOO" := by unfold Path; decide +kernel
  rw [show X (W j)=224032379406084086+2^22*(57982058496*j) by unfold X W w t; omega,
      show 9462038019812009+10271347716390912*j=9462038019812009+3^11*(57982058496*j) by omega]
  exact liftPath base _

theorem Xs (j : Nat) : Path (X (s j)) 2 (9462038019812009+10271347716390912*j) 0 0 "EE" := by
  have base : Path 37848152079248036 2 9462038019812009 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (s j)=37848152079248036+2^2*(10271347716390912*j) by unfold X s; omega,
      show 9462038019812009+10271347716390912*j=9462038019812009+3^0*(10271347716390912*j) by omega]
  exact liftPath base _

theorem Ys (j : Nat) : Path (Y (s j)) 9 (5987695934412287+6499837226778624*j) 2 10 "EOOEEEEEE" := by
  have base : Path 340633368713232326 9 5987695934412287 2 10 "EOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (s j)=340633368713232326+2^9*(722204136308736*j) by unfold Y s; omega,
      show 5987695934412287+6499837226778624*j=5987695934412287+3^2*(722204136308736*j) by omega]
  exact liftPath base _

theorem Xr (j : Nat) : Path (X (r j)) 2 (5987695934412287+6499837226778624*j) 2 5 "OO" := by
  have base : Path 2661198193072127 2 5987695934412287 2 5 "OO" := by unfold Path; decide +kernel
  rw [show X (r j)=2661198193072127+2^2*(722204136308736*j) by unfold X r; omega,
      show 5987695934412287+6499837226778624*j=5987695934412287+3^2*(722204136308736*j) by omega]
  exact liftPath base _

theorem Yr (j : Nat) : Path (Y (r j)) 0 (23950783737649145+25999348907114496*j) 0 0 "" := by
  have base : Path 23950783737649145 0 23950783737649145 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (r j)=23950783737649145+2^0*(25999348907114496*j) by unfold Y r; omega,
      show 23950783737649145+25999348907114496*j=23950783737649145+3^0*(25999348907114496*j) by omega]
  exact liftPath base _

theorem YW (j : Nat) : Path (Y (W j)) 27 (23950783737649145+25999348907114496*j) 13 515659912 "EEEOEEEEOOOEEOEOOEOOEOOOOEE" := by
  have base : Path 2016291414654756776 27 23950783737649145 13 515659912 "EEEOEEEEOOOEEOEOOEOOEOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (W j)=2016291414654756776+2^27*(16307453952*j) by unfold Y W w t; omega,
      show 23950783737649145+25999348907114496*j=23950783737649145+3^13*(16307453952*j) by omega]
  exact liftPath base _

theorem direct (j : Nat) (ps : Transfer (s j)) (pr : Transfer (r j)) : Transfer (W j) := by
  intro hx
  have a := (converges_shift _ 22).mpr hx
  rw [(XW j).1,← (Xs j).1] at a
  have b := (converges_shift _ 9).mpr (ps ((converges_shift _ 2).mp a))
  rw [(Ys j).1,← (Xr j).1] at b
  have c := (converges_shift _ 0).mpr (pr ((converges_shift _ 2).mp b))
  rw [(Yr j).1,← (YW j).1] at c
  exact (converges_shift _ 27).mp c

theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨rs,sw⟩ := prices j
  exact direct j (ih _ sw (sBase j).1 (sBase j).2)
    (ih _ (Nat.lt_trans rs sw) (rBase j).1 (rBase j).2)

private theorem inverseStep (x z : Nat)
    (eq : 7625597484987*x+6569646007068=33554432*(16385+32768*z)) :
    x+1099511627776*(2747814803771*x+2169200671961)=1012877872748+1099511627776*(396199030131*z) := by
  have lifted := congrArg (fun n : Nat => 396199030131*n) eq
  dsimp only at lifted
  simp only [Nat.mul_add,← Nat.mul_assoc] at lifted ⊢
  rw [← Nat.add_assoc,Nat.add_comm x (_*x),← Nat.succ_mul]
  apply Nat.add_right_cancel (m := 217826014503706258977172)
  rw [Nat.add_assoc,Nat.add_right_comm (n := 1012877872748)]
  exact lifted

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
private theorem pivotQuotient (d' e' : Nat) (odd : d'%2=1)
    (hs : sigma (G 10 d')=3) (hp : pivotIndex 10 d'+1=8192*e')
    : 6561*(d'/4)+4921=8192*e' ∧ d'=4*(d'/4)+3 := by
  have hn : G 10 d'%4 ≠ 1 := by intro h; simp [sigma,h] at hs
  simp only [pivotIndex,J,if_neg hn,G,Nat.reduceSub,Nat.reducePow] at hp
  simp only [G,Nat.reduceSub,Nat.reducePow] at hn
  rw [if_neg hn] at hp
  rw [Nat.mul_mod] at hn
  have hd : d'%4=3 := by clear hp hs; simp at hn; omega
  have form : d'=4*(d'/4)+3 := by rw [← hd,Nat.add_comm,Nat.mod_add_div]
  let k := d'/4
  have he : 6561*k+4921=8192*e' := by
    rw [form] at hp
    change ((3*(6561*(4*k+3))-1)/4-2)/3+1=8192*e' at hp
    have num : 3*(6561*(4*k+3))-1=4*(19683*k+14762) := by
      apply Nat.sub_eq_of_eq_add
      simp only [Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]
    have num' : 19683*k+14762-2=3*(6561*k+4920) := by
      apply Nat.sub_eq_of_eq_add
      simp only [Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]
    rw [num,Nat.mul_div_cancel_left _ (by decide),num',Nat.mul_div_cancel_left _ (by decide)] at hp
    rw [Nat.add_assoc] at hp
    exact hp
  exact ⟨he,form⟩

theorem producerIdentity (x d' e' : Nat) (hb : B x+1=1024*d') (odd : d'%2=1)
    (hs : sigma (G 10 d')=3) (hp : pivotIndex 10 d'+1=8192*e')
    : 33554432*e'=6561*(1884+2187*x)+1024 := by
  obtain ⟨he,form⟩ := pivotQuotient d' e' odd hs hp
  let k := d'/4
  unfold B at hb
  have book : 33554432*e'=6561*(1884+2187*x)+1024 := by
    change d'=4*k+3 at form
    have hb' : 1884+2187*x=1024*d' := by rw [Nat.add_right_comm] at hb; exact hb
    rw [hb',form,show 33554432*e'=4096*(8192*e') by rw [← Nat.mul_assoc],← he]
    simp only [Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]
    rfl
  exact book

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem exhaustive (x d' e' : Nat) (hb : B x+1=1024*d') (odd : d'%2=1)
    (hs : sigma (G 10 d')=3) (hp : pivotIndex 10 d'+1=8192*e')
    (hl : (3^12*e')%32768=16385) : ∃ j, x=t j := by
  have book := producerIdentity x d' e' hb odd hs hp
  let z := 531441*e'/32768
  have hz : 531441*e'=16385+32768*z := by
    change (531441*e')%32768=16385 at hl
    rw [← hl]; exact (Nat.mod_add_div _ _).symm
  have eq : 7625597484987*x+6569646007068=33554432*(16385+32768*z) := by
    calc
      _ = 531441*(6561*(1884+2187*x)+1024) := by simp only [Nat.mul_add,← Nat.mul_assoc]; rw [Nat.add_right_comm,Nat.add_comm]
      _ = 33554432*(531441*e') := by rw [← book,← Nat.mul_assoc,← Nat.mul_assoc]
      _ = _ := by rw [hz]
  have rearr := inverseStep x z eq
  have rem := congrArg (fun n : Nat => n%1099511627776) rearr
  simp only [Nat.add_mul_mod_self_left] at rem
  change x%1099511627776=1012877872748 at rem
  exact ⟨x/1099511627776,by unfold t; rw [← rem,Nat.mod_add_div]⟩

theorem transferProducer (x d' e' : Nat) (hb : B x+1=1024*d') (odd : d'%2=1)
    (hs : sigma (G 10 d')=3) (hp : pivotIndex 10 d'+1=8192*e')
    (hl : (3^12*e')%32768=16385) (ih : LocalIH x) : Transfer (w x) := by
  obtain ⟨j,rfl⟩ := exhaustive x d' e' hb odd hs hp hl
  exact transfer j ih
end Base0WholeL14

