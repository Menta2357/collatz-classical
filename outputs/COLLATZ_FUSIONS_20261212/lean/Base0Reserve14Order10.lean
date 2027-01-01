import Base0Orders10To12
namespace Base0Reserve14Order10
open CollatzCharacterBridge.CoberturaInverted Base0Orders10To12 Base0Regional574 Base0Variable620 Base0Early620 VecinosResiduals
def t (j : Nat) := 37342828+2^34*j
def d (j : Nat) := 79754655+36691771392*j
def v (j : Nat) := 130817572863+60183678025728*j
def a (j : Nat) := 413448131518+190210142896128*j
def b (j : Nat) := 2514533483076+1156831381426176*j
theorem producer (j : Nat) : t j%1024=620 ∧ B (t j)+1=2^10*d j ∧ d j%2=1 ∧
    sigma (G 10 (d j))=3 ∧ pivotIndex 10 (d j)=v j ∧
    v j+1=16384*(7984471+3673320192*j) ∧ (7984471+3673320192*j)%2=1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> (try simp only [t,B,sigma,pivotIndex,J,G,v,d,Nat.reducePow,Nat.reduceSub,Nat.reduceMul]) <;> first | omega | (split <;> omega)
theorem prices (j : Nat) : a j<w (t j) ∧ b j<w (t j) := by unfold a b w t; omega
theorem aBase (j : Nat) : LowRank (a j) ∧ Eligible0 (a j) := by
  have facts : a j%4=2 ∧ (a j+1)%3=2 ∧ (a j+1)%8192=5055 := by unfold a; omega
  refine ⟨⟨6,6460127055+2972033482752*j,by decide,by omega,by unfold a; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨i,k,c,f,_,_⟩ | ⟨i,k,c,f,_,_⟩) <;> omega
theorem bBase (j : Nat) : LowRank (b j) ∧ Eligible0 (b j) := by
  have facts : b j%4=0 ∧ (b j+1)%3=1 ∧ (b j+1)%4096=581 := by unfold b; omega
  refine ⟨⟨1,1257266741539+578415690713088*j,by decide,by omega,by unfold b; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨i,k,c,f,res,phase⟩ | ⟨i,k,c,f,_,_⟩)
    · unfold b at f
      cases k with
      | zero => simp at res phase; omega
      | succ k =>
        have eq : 2*4^(k+1)*c=8*(4^k*c) := by rw [Nat.pow_succ]; change 2*(4^k*4)*c=(2*4)*(4^k*c); ac_rfl
        rw [eq] at res
        omega
    · omega
theorem Xa (j : Nat) : Path (X (a j)) 8 (392452718591+180551034077184*j) 4 260 "EEOOOOEE" := by
  have base : Path 1240344394556 8 392452718591 4 260 "EEOOOOEE" := by unfold Path; decide +kernel
  rw [show X (a j)=1240344394556+2^8*(2229025112064*j) by unfold X a; omega,
      show 392452718591+180551034077184*j=392452718591+3^4*(2229025112064*j) by omega]
  exact liftPath base _
theorem Ya (j : Nat) : Path (Y (a j)) 18 (7543600449230+3470494144278528*j) 11 889238 "EOOOOEEEOOOOEOOOEE" := by
  have base : Path 11163099551006 18 7543600449230 11 889238 "EOOOOEEEOOOOEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (a j)=11163099551006+2^18*(19591041024*j) by unfold Y a; omega,
      show 7543600449230+3470494144278528*j=7543600449230+3^11*(19591041024*j) by omega]
  exact liftPath base _
theorem Yv (j : Nat) : Path (Y (v j)) 22 (149177645603+68630377364883*j) 11 732125 "OEOOEOOEOOEOOEEOEOEEEE" := by
  have base : Path 3532074467321 22 149177645603 11 732125 "OEOOEOOEOOEOOEEOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (v j)=3532074467321+2^22*(387420489*j) by unfold Y v; omega,
      show 149177645603+68630377364883*j=149177645603+3^11*(387420489*j) by omega]
  exact liftPath base _
theorem Yb (j : Nat) : Path (Y (b j)) 12 (149177645603+68630377364883*j) 2 2240 "EEEEEEOEEEEO" := by
  have base : Path 67892404043072 12 149177645603 2 2240 "EEEEEEOEEEEO" := by unfold Path; decide +kernel
  rw [show Y (b j)=67892404043072+2^12*(7625597484987*j) by unfold Y b; omega,
      show 149177645603+68630377364883*j=149177645603+3^2*(7625597484987*j) by omega]
  exact liftPath base _
theorem pivot (j : Nat) (pa : Transfer (a j)) (pb : Transfer (b j)) : Transfer (v j) := by
  intro hx
  have ha : Converges (TerrasClock.orbit (X (a j)) 8) := by
    rw [(Xa j).1,show 392452718591+180551034077184*j=X (v j) by unfold X v; omega]
    exact hx
  have hb := (converges_shift _ 18).mpr (pa ((converges_shift _ 8).mp ha))
  rw [(Ya j).1,show 7543600449230+3470494144278528*j=X (b j) by unfold X b; omega] at hb
  have hy := (converges_shift _ 12).mpr (pb hb)
  rw [(Yb j).1,← (Yv j).1] at hy
  exact (converges_shift _ 22).mp hy
theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨phase,en,od,_,eq,_⟩ := producer j
  obtain ⟨_,xv,yv,_,_⟩ := labels (t j) 10 (d j) (by decide) (by decide) en od
  obtain ⟨l,rCut⟩ := Base0Early620.cut (t j) 10 (d j) (by decide) en od
  rw [← xv,eq] at l
  rw [← yv,eq] at rCut
  obtain ⟨lt,rank,elig⟩ := Base0Orders10To12.aBase (t j) 10 (d j) phase (by decide) (by decide) en od
  obtain ⟨aw,bw⟩ := prices j
  have pv := pivot j (ih _ aw (aBase j).1 (aBase j).2)
    (ih _ bw (bBase j).1 (bBase j).2)
  intro hx
  have c := (converges_shift _ 25).mpr hx
  rw [l] at c
  have cv := pv c
  rw [← rCut] at cv
  have cy := ih _ lt rank elig ((converges_shift _ 12).mp cv)
  apply (converges_shift _ 13).mp
  rw [(py _).1]; exact cy
end Base0Reserve14Order10
