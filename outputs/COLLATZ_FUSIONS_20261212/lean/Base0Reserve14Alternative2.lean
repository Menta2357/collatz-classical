import Base0Reserve14Gap7
namespace Base0Reserve14Alternative2
open CollatzCharacterBridge.CoberturaInverted Base0Orders10To12 Base0Regional574 Base0Variable620 Base0Early620 VecinosResiduals
open Base0Reserve14Gap7 (t d v A Resolves producer prices Xa)
def q (s : Nat) := 2+2^24*s
def b (s : Nat) := 550307960976+4052555153018976267*s
theorem price (s : Nat) : b s<w (t (q s)) := by unfold b w t q; omega
theorem outside (s : Nat) : ¬ Resolves (A (q s)) := by
  have residue : A (q s)%512=352 := by unfold A q; omega
  have impossible (x : Nat) (r : Resolves x) (hm : x%512=352) : False := by
    cases r <;> omega
  exact fun h => impossible _ h residue
theorem bBase (u : Nat) : LowRank (b (8*u)) ∧ Eligible0 (b (8*u)) := by
  have facts : b (8*u)%8=0 ∧ (b (8*u)+1)%3=1 := by unfold b; omega
  refine ⟨⟨1,275153980489+16210220612075905068*u,by decide,by omega,by unfold b; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨i,k,c,f,e,_⟩ | ⟨i,k,c,f,_,_⟩)
    · have ev : 9*i+1=2*(4^k*c) := by rw [← Nat.mul_assoc]; exact e
      omega
    · omega
theorem Ya (s : Nat) : Path (Y (Base0Reserve14Gap7.a (q s))) 47 (1650923882930+12157665459056928801*s) 26 119556347504050 "EOOOOEEEOOOOEOOOEEEOOOEOEOEOOEEOOOOEEOEOOEEEEEO" := by
  have base : Path 91408003585310 47 1650923882930 26 119556347504050 "EOOOOEEEOOOOEOOOEEEOOOEOEOEOOEEOOOOEEOEOOEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (Base0Reserve14Gap7.a (q s))=91408003585310+2^47*(4782969*s) by unfold Y Base0Reserve14Gap7.a q; omega,
      show 1650923882930+12157665459056928801*s=1650923882930+3^26*(4782969*s) by omega]
  exact liftPath base _
theorem Yv (s : Nat) : Path (Y (v (q s))) 39 (14858314946372+109418989131512359209*s) 24 2334947855911 "OEOOEOOEOOEOOEEOOOEOOOOOEEEOEOEOEOOOOEE" := by
  have base : Path 28922063634425 39 14858314946372 24 2334947855911 "OEOOEOOEOOEOOEEOOOEOOOOOEEEOEOEOEOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (v (q s))=28922063634425+2^39*(387420489*s) by unfold Y v q; omega,
      show 14858314946372+109418989131512359209*s=14858314946372+3^24*(387420489*s) by omega]
  exact liftPath base _
theorem pivot (s : Nat) (pa : Transfer (Base0Reserve14Gap7.a (q s))) (pb : Transfer (b s)) : Transfer (v (q s)) := by
  intro hx
  have ha : Converges (TerrasClock.orbit (X (Base0Reserve14Gap7.a (q s))) 8) := by
    rw [(Xa (q s)).1,show 392452718591+1410554953728*q s=X (v (q s)) by unfold X v; omega]
    exact hx
  have hb := (converges_shift _ 47).mpr (pa ((converges_shift _ 8).mp ha))
  rw [(Ya s).1, show 1650923882930+12157665459056928801*s=X (b s) by unfold X b; omega] at hb
  apply (converges_shift _ 39).mp
  rw [(Yv s).1, show 14858314946372+109418989131512359209*s=Y (b s) by unfold Y b; omega]
  exact pb hb

theorem transfer_of_b (s : Nat) (ih : LocalIH (t (q s))) (pb : Transfer (b s)) :
    Transfer (w (t (q s))) := by
  let j := q s
  obtain ⟨phase,en,od,_,eq,_⟩ := producer j
  obtain ⟨_,xv,yv,_,_⟩ := labels (t j) 10 (d j) (by decide) (by decide) en od
  obtain ⟨l,rCut⟩ := Base0Early620.cut (t j) 10 (d j) (by decide) en od
  rw [← xv,eq] at l
  rw [← yv,eq] at rCut
  obtain ⟨lt,rank,elig⟩ := Base0Orders10To12.aBase (t j) 10 (d j) phase (by decide) (by decide) en od
  have pv := pivot s (ih _ (prices j).1 (Base0Reserve14Gap7.aBase j).1 (Base0Reserve14Gap7.aBase j).2) pb
  intro hx
  have c := (converges_shift _ 25).mpr hx
  rw [l] at c
  have cv := pv c
  rw [← rCut] at cv
  have cy := ih _ lt rank elig ((converges_shift _ 12).mp cv)
  apply (converges_shift _ 13).mp
  rw [(py _).1]; exact cy

theorem transfer_two (u : Nat) (ih : LocalIH (t (q (8*u)))) :
    Transfer (w (t (q (8*u)))) :=
  transfer_of_b (8*u) ih (ih _ (price _) (bBase u).1 (bBase u).2)

end Base0Reserve14Alternative2

