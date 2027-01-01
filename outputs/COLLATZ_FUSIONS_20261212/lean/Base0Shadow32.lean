import Base0Orders10To12
namespace Base0Shadow32
open CollatzCharacterBridge.CoberturaInverted Base0Orders10To12 Base0Regional574 Base0Variable620 Base0Early620

def t (j : Nat) := 23475224034621993373292+2^76*j
def v (j : Nat) := 82237257440663028092772351+264690615166459501149683712*j
def d (j : Nat) := 50137026331756151862687+161372117156811157536768*j
def e (j : Nat) := 10038727714924686046481+32310866109186950823936*j
def terminal (j : Nat) := 18066658272030111219500486+58149737003040059690390169*j

theorem producer (j : Nat) : t j%1024=620 ∧ B (t j)+1=2^10*d j ∧ d j%2=1 ∧
    sigma (G 10 (d j))=3 ∧ pivotIndex 10 (d j)=v j ∧ v j+1=8192*e j ∧
    e j%2=1 ∧ (3^12*e j)%2^32=1 := by
  have modH : (3^12*e j)%2^32=1 := by
    rw [show 3^12*e j=1+2^32*(1242149503796196095+3998009254208864256*j) by unfold e; omega,Nat.add_mul_mod_self_left]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,modH⟩ <;> simp only [t,B,sigma,pivotIndex,J,G,v,d,e,Nat.reducePow,Nat.reduceSub,Nat.reduceMul] <;> first | omega | (split <;> omega)



set_option maxRecDepth 8192 in
theorem bookX (j : Nat) : Path (X (v j)) 64 (terminal j) 38 11076780691305307481 "OOOOOOOOOOOOOEEEOEOEOEOEOEOEOEOEOEOEOEOEOEOEOOOOOOOEEOEOEEOEEOEE" := by
  have b : Path 246711772321989084278317055 64 18066658272030111219500486 38 11076780691305307481 "OOOOOOOOOOOOOEEEOEOEOEOEOEOEOEOEOEOEOEOEOEOEOOOOOOOEEOEOEEOEEOEE" := by unfold Path; decide +kernel
  rw [show X (v j)=246711772321989084278317055+2^64*(43046721*j) by unfold X v; omega,
      show terminal j=18066658272030111219500486+3^38*(43046721*j) by unfold terminal; omega]
  exact liftPath b _

set_option maxRecDepth 8192 in
theorem bookY (j : Nat) : Path (Y (v j)) 64 (terminal j) 36 10776591420711309239 "OEOOEOOEOOEOOOOOEEOEOOEOOEOOEOOEOOEOOEOOEOOEOEOOEEEEOEOEEOEEEEEO" := by
  have b : Path 2220405950897901758504853497 64 18066658272030111219500486 36 10776591420711309239 "OEOOEOOEOOEOOOOOEEOEOOEOOEOOEOOEOOEOOEOOEOOEOEOOEEEEOEOEEOEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (v j)=2220405950897901758504853497+2^64*(387420489*j) by unfold Y v; omega,
      show terminal j=18066658272030111219500486+3^36*(387420489*j) by unfold terminal; omega]
  exact liftPath b _

theorem pivot (j : Nat) : Transfer (v j) := by
  intro hx
  have c := (converges_shift _ 64).mpr hx
  rw [(bookX j).1,← (bookY j).1] at c
  exact (converges_shift _ 64).mp c

theorem transfer (j : Nat) (ih : LocalIH (t j)) : Transfer (w (t j)) := by
  obtain ⟨phase,en,od,_,eq,_⟩ := producer j
  obtain ⟨_,xv,yv,_,_⟩ := labels (t j) 10 (d j) (by decide) (by decide) en od
  obtain ⟨l,r⟩ := cut (t j) 10 (d j) (by decide) en od
  rw [← xv,eq] at l
  rw [← yv,eq] at r
  obtain ⟨lt,rank,elig⟩ := aBase (t j) 10 (d j) phase (by decide) (by decide) en od
  intro hx
  have c := (converges_shift _ 25).mpr hx
  rw [l] at c
  have cv := pivot j c
  rw [← r] at cv
  have cy := ih _ lt rank elig ((converges_shift _ 12).mp cv)
  apply (converges_shift _ 13).mp
  rw [(py _).1]; exact cy
end Base0Shadow32
