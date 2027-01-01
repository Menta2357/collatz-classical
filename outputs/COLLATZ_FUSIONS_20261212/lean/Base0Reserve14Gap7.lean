import Base0Orders10To12
namespace Base0Reserve14Gap7
open CollatzCharacterBridge.CoberturaInverted Base0Orders10To12 Base0Regional574 Base0Variable620 Base0Early620 VecinosResiduals
def t (j : Nat) := 37342828+2^27*j
def d (j : Nat) := 79754655+286654464*j
def v (j : Nat) := 130817572863+470184984576*j
def a (j : Nat) := 413448131518+1486016741376*j
def b (j : Nat) := 2514533483076+9037745167392*j
theorem producer (j : Nat) : t j%1024=620 ∧ B (t j)+1=2^10*d j ∧ d j%2=1 ∧
    sigma (G 10 (d j))=3 ∧ pivotIndex 10 (d j)=v j ∧
    v j+1=16384*(7984471+28697814*j) ∧ (7984471+3673320192*j)%2=1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> (try simp only [t,B,sigma,pivotIndex,J,G,v,d,Nat.reducePow,Nat.reduceSub,Nat.reduceMul]) <;> first | omega | (split <;> omega)
theorem prices (j : Nat) : a j<w (t j) ∧ b j<w (t j) := by unfold a b w t; omega
theorem aBase (j : Nat) : LowRank (a j) ∧ Eligible0 (a j) := by
  have facts : a j%4=2 ∧ (a j+1)%3=2 ∧ (a j+1)%8192=5055 := by unfold a; omega
  refine ⟨⟨6,6460127055+23219011584*j,by decide,by omega,by unfold a; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨i,k,c,f,_,_⟩ | ⟨i,k,c,f,_,_⟩) <;> omega
theorem bBase (j : Nat) (even : j%2=0) : LowRank (b j) ∧ Eligible0 (b j) := by
  have facts : b j%4=0 ∧ (b j+1)%3=1 ∧ (b j+1)%32=5 := by unfold b; omega
  refine ⟨⟨1,1257266741539+4518872583696*j,by decide,by omega,by unfold b; omega⟩,?_,?_,?_⟩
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
def A (j : Nat) := 2121637626346+7625597484987*j
theorem bNeighbor (j : Nat) (odd : j%2=1) : Transfer (b j) := by
  let u := 628633370769+2259436291848*j
  let c := 2828850168461+10167463313316*j
  have eq : b j=4*u := by unfold b u; omega
  have reserve : 9*u+1=2*4^0*c := by unfold u c; omega
  have phase : (3^0*c)%8=1 := by unfold c; omega
  rw [eq]
  exact (Base0Neighbors.base0_even_transfer Fusion701Cobertura.stable u 0 c reserve phase).mp
theorem Xa (j : Nat) : Path (X (a j)) 8 (392452718591+1410554953728*j) 4 260 "EEOOOOEE" := by
  have base : Path 1240344394556 8 392452718591 4 260 "EEOOOOEE" := by unfold Path; decide +kernel
  rw [show X (a j)=1240344394556+2^8*(17414258688*j) by unfold X a; omega,
      show 392452718591+1410554953728*j=392452718591+3^4*(17414258688*j) by omega]
  exact liftPath base _
theorem Ya (j : Nat) : Path (Y (a j)) 18 (7543600449230+27113235502176*j) 11 889238 "EOOOOEEEOOOOEOOOEE" := by
  have base : Path 11163099551006 18 7543600449230 11 889238 "EOOOOEEEOOOOEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (a j)=11163099551006+2^18*(153055008*j) by unfold Y a; omega,
      show 7543600449230+27113235502176*j=7543600449230+3^11*(153055008*j) by omega]
  exact liftPath base _
theorem Yv (j : Nat) : Path (Y (v j)) 15 (A j+7) 9 55861 "OEOOEOOEOOEOOEE" := by
  have base : Path 3532074467321 15 2121637626353 9 55861 "OEOOEOOEOOEOOEE" := by unfold Path; decide +kernel
  rw [show Y (v j)=3532074467321+2^15*(387420489*j) by unfold Y v; omega,
      show A j+7=2121637626353+3^9*(387420489*j) by unfold A; omega]
  exact liftPath base _
theorem Yb (j : Nat) : Path (Y (b j)) 5 (A j) 0 0 "EEEEE" := by
  have base : Path 67892404043072 5 2121637626346 0 0 "EEEEE" := by unfold Path; decide +kernel
  rw [show Y (b j)=67892404043072+2^5*(7625597484987*j) by unfold Y b; omega,
      show A j=2121637626346+3^0*(7625597484987*j) by unfold A; omega]
  exact liftPath base _
theorem pivot (j : Nat) (pa : Transfer (a j)) (pb : Transfer (b j)) (gap : Converges (A j) → Converges (A j+7)) : Transfer (v j) := by
  intro hx
  have ha : Converges (TerrasClock.orbit (X (a j)) 8) := by
    rw [(Xa j).1,show 392452718591+1410554953728*j=X (v j) by unfold X v; omega]
    exact hx
  have hb := (converges_shift _ 18).mpr (pa ((converges_shift _ 8).mp ha))
  rw [(Ya j).1,show 7543600449230+27113235502176*j=X (b j) by unfold X b; omega] at hb
  have hy := (converges_shift _ 5).mpr (pb hb)
  rw [(Yb j).1] at hy
  have hz := gap hy
  rw [← (Yv j).1] at hz
  exact (converges_shift _ 15).mp hz
theorem transfer (j : Nat) (ih : LocalIH (t j)) (gap : Converges (A j) → Converges (A j+7)) : Transfer (w (t j)) := by
  obtain ⟨phase,en,od,_,eq,_⟩ := producer j
  obtain ⟨_,xv,yv,_,_⟩ := labels (t j) 10 (d j) (by decide) (by decide) en od
  obtain ⟨l,rCut⟩ := Base0Early620.cut (t j) 10 (d j) (by decide) en od
  rw [← xv,eq] at l
  rw [← yv,eq] at rCut
  obtain ⟨lt,rank,elig⟩ := Base0Orders10To12.aBase (t j) 10 (d j) phase (by decide) (by decide) en od
  obtain ⟨aw,bw⟩ := prices j
  have pb : Transfer (b j) := by
    by_cases h : j%2=0
    · exact ih _ bw (bBase j h).1 (bBase j h).2
    · exact bNeighbor j (by omega)
  have pv := pivot j (ih _ aw (aBase j).1 (aBase j).2) pb gap
  intro hx
  have c := (converges_shift _ 25).mpr hx
  rw [l] at c
  have cv := pv c
  rw [← rCut] at cv
  have cy := ih _ lt rank elig ((converges_shift _ 12).mp cv)
  apply (converges_shift _ 13).mp
  rw [(py _).1]; exact cy

theorem returnL (j : Nat) : Path (32*j+11) 5 (10+27*j) 3 23 "OOEOE" := by
  have base : Path 11 5 10 3 23 "OOEOE" := by unfold Path; decide +kernel
  rw [show 32*j+11=11+2^5*(1*j) by omega,
      show 10+27*j=10+3^3*(1*j) by omega]
  exact liftPath base _
theorem returnR (j : Nat) : Path (32*j+18) 5 (17+27*j) 3 58 "EOEOO" := by
  have base : Path 18 5 17 3 58 "EOEOO" := by unfold Path; decide +kernel
  rw [show 32*j+18=18+2^5*(1*j) by omega,
      show 17+27*j=17+3^3*(1*j) by omega]
  exact liftPath base _
theorem exitL0 (j : Nat) : Path (106+128*j) 7 (8+9*j) 2 70 "EOEEEEO" := by
  have base : Path 106 7 8 2 70 "EOEEEEO" := by unfold Path; decide +kernel
  rw [show 106+128*j=106+2^7*(1*j) by omega,
      show 8+9*j=8+3^2*(1*j) by omega]
  exact liftPath base _
theorem exitR0 (j : Nat) : Path (113+128*j) 7 (8+9*j) 2 7 "OEOEEEE" := by
  have base : Path 113 7 8 2 7 "OEOEEEE" := by unfold Path; decide +kernel
  rw [show 113+128*j=113+2^7*(1*j) by omega,
      show 8+9*j=8+3^2*(1*j) by omega]
  exact liftPath base _
theorem exitL1 (j : Nat) : Path (68+256*j) 8 (8+27*j) 3 212 "EEOEOEEO" := by
  have base : Path 68 8 8 3 212 "EEOEOEEO" := by unfold Path; decide +kernel
  rw [show 68+256*j=68+2^8*(1*j) by omega,
      show 8+27*j=8+3^3*(1*j) by omega]
  exact liftPath base _
theorem exitR1 (j : Nat) : Path (75+256*j) 8 (8+27*j) 3 23 "OOEOEEEE" := by
  have base : Path 75 8 8 3 23 "OOEOEEEE" := by unfold Path; decide +kernel
  rw [show 75+256*j=75+2^8*(1*j) by omega,
      show 8+27*j=8+3^3*(1*j) by omega]
  exact liftPath base _
theorem exitL2 (j : Nat) : Path (10+256*j) 8 (2+27*j) 3 242 "EOEEEOEO" := by
  have base : Path 10 8 2 3 242 "EOEEEOEO" := by unfold Path; decide +kernel
  rw [show 10+256*j=10+2^8*(1*j) by omega,
      show 2+27*j=2+3^3*(1*j) by omega]
  exact liftPath base _
theorem exitR2 (j : Nat) : Path (17+256*j) 8 (2+27*j) 3 53 "OEOEEOEE" := by
  have base : Path 17 8 2 3 53 "OEOEEOEE" := by unfold Path; decide +kernel
  rw [show 17+256*j=17+2^8*(1*j) by omega,
      show 2+27*j=2+3^3*(1*j) by omega]
  exact liftPath base _
theorem exitL3 (j : Nat) : Path (4+512*j) 9 (2+81*j) 4 700 "EEOEOEOEO" := by
  have base : Path 4 9 2 4 700 "EEOEOEOEO" := by unfold Path; decide +kernel
  rw [show 4+512*j=4+2^9*(1*j) by omega,
      show 2+81*j=2+3^4*(1*j) by omega]
  exact liftPath base _
theorem exitR3 (j : Nat) : Path (11+512*j) 9 (2+81*j) 4 133 "OOEOEEOEE" := by
  have base : Path 11 9 2 4 133 "OOEOEEOEE" := by unfold Path; decide +kernel
  rw [show 11+512*j=11+2^9*(1*j) by omega,
      show 2+81*j=2+3^4*(1*j) by omega]
  exact liftPath base _
theorem exitL4 (j : Nat) : Path (458+512*j) 9 (74+81*j) 4 790 "EOEEEOOEO" := by
  have base : Path 458 9 74 4 790 "EOEEEOOEO" := by unfold Path; decide +kernel
  rw [show 458+512*j=458+2^9*(1*j) by omega,
      show 74+81*j=74+3^4*(1*j) by omega]
  exact liftPath base _
theorem exitR4 (j : Nat) : Path (465+512*j) 9 (74+81*j) 4 223 "OEOEEOOEE" := by
  have base : Path 465 9 74 4 223 "OEOEEOOEE" := by unfold Path; decide +kernel
  rw [show 465+512*j=465+2^9*(1*j) by omega,
      show 74+81*j=74+3^4*(1*j) by omega]
  exact liftPath base _
theorem exitL5 (j : Nat) : Path (198+512*j) 9 (11+27*j) 3 286 "EOOEEEEEO" := by
  have base : Path 198 9 11 3 286 "EOOEEEEEO" := by unfold Path; decide +kernel
  rw [show 198+512*j=198+2^9*(1*j) by omega,
      show 11+27*j=11+3^3*(1*j) by omega]
  exact liftPath base _
theorem exitR5 (j : Nat) : Path (205+512*j) 9 (11+27*j) 3 97 "OEEOEEOEE" := by
  have base : Path 205 9 11 3 97 "OEEOEEOEE" := by unfold Path; decide +kernel
  rw [show 205+512*j=205+2^9*(1*j) by omega,
      show 11+27*j=11+3^3*(1*j) by omega]
  exact liftPath base _
theorem exitL6 (j : Nat) : Path (197+512*j) 9 (11+27*j) 3 313 "OEEEOEEEO" := by
  have base : Path 197 9 11 3 313 "OEEEOEEEO" := by unfold Path; decide +kernel
  rw [show 197+512*j=197+2^9*(1*j) by omega,
      show 11+27*j=11+3^3*(1*j) by omega]
  exact liftPath base _
theorem exitR6 (j : Nat) : Path (204+512*j) 9 (11+27*j) 3 124 "EEOOEEOEE" := by
  have base : Path 204 9 11 3 124 "EEOOEEOEE" := by unfold Path; decide +kernel
  rw [show 204+512*j=204+2^9*(1*j) by omega,
      show 11+27*j=11+3^3*(1*j) by omega]
  exact liftPath base _
inductive Resolves : Nat → Prop
  | step (x : Nat) : Resolves (27*x+10) → Resolves (32*x+11)
  | exit0 (x : Nat) : Resolves (106+128*x)
  | exit1 (x : Nat) : Resolves (68+256*x)
  | exit2 (x : Nat) : Resolves (10+256*x)
  | exit3 (x : Nat) : Resolves (4+512*x)
  | exit4 (x : Nat) : Resolves (458+512*x)
  | exit5 (x : Nat) : Resolves (198+512*x)
  | exit6 (x : Nat) : Resolves (197+512*x)
theorem return_decreases (x : Nat) : 27*x+10<32*x+11 := by omega
theorem resolves {a : Nat} (h : Resolves a) : Converges a → Converges (a+7) := by
  induction h with
  | step x _ ih =>
    intro h
    have l := (converges_shift _ 5).mpr h
    rw [(returnL x).1] at l
    have r := ih (by simpa only [Nat.add_comm] using l)
    apply (converges_shift _ 5).mp
    rw [show 32*x+11+7=32*x+18 by omega,(returnR x).1]
    simpa only [show 27*x+10+7=17+27*x by omega] using r
  | exit0 x =>
    intro h
    have l := (converges_shift _ 7).mpr h
    rw [(exitL0 x).1] at l
    apply (converges_shift _ 7).mp
    rw [show 106+128*x+7=113+128*x by omega,(exitR0 x).1]
    exact l
  | exit1 x =>
    intro h
    have l := (converges_shift _ 8).mpr h
    rw [(exitL1 x).1] at l
    apply (converges_shift _ 8).mp
    rw [show 68+256*x+7=75+256*x by omega,(exitR1 x).1]
    exact l
  | exit2 x =>
    intro h
    have l := (converges_shift _ 8).mpr h
    rw [(exitL2 x).1] at l
    apply (converges_shift _ 8).mp
    rw [show 10+256*x+7=17+256*x by omega,(exitR2 x).1]
    exact l
  | exit3 x =>
    intro h
    have l := (converges_shift _ 9).mpr h
    rw [(exitL3 x).1] at l
    apply (converges_shift _ 9).mp
    rw [show 4+512*x+7=11+512*x by omega,(exitR3 x).1]
    exact l
  | exit4 x =>
    intro h
    have l := (converges_shift _ 9).mpr h
    rw [(exitL4 x).1] at l
    apply (converges_shift _ 9).mp
    rw [show 458+512*x+7=465+512*x by omega,(exitR4 x).1]
    exact l
  | exit5 x =>
    intro h
    have l := (converges_shift _ 9).mpr h
    rw [(exitL5 x).1] at l
    apply (converges_shift _ 9).mp
    rw [show 198+512*x+7=205+512*x by omega,(exitR5 x).1]
    exact l
  | exit6 x =>
    intro h
    have l := (converges_shift _ 9).mpr h
    rw [(exitL6 x).1] at l
    apply (converges_shift _ 9).mp
    rw [show 197+512*x+7=204+512*x by omega,(exitR6 x).1]
    exact l
theorem transfer_of_resolves (j : Nat) (ih : LocalIH (t j)) (h : Resolves (A j)) : Transfer (w (t j)) :=
  transfer j ih (resolves h)
end Base0Reserve14Gap7

