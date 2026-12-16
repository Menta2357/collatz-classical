import Base0Variable620
import VecinosResiduals

namespace Base0Reserve15Witness
open CollatzCharacterBridge.CoberturaInverted Base0Variable620 VecinosResiduals
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def Outside : Prop :=
  ∀ i, LowRank i → Eligible0 i → i%73728 ≠ 63484 → Transfer i

def orig (j : Nat) : Nat := 86865851611132 + 115699539186647299839021270648563707381598615552361084141699072*j
def piv (j : Nat) : Nat := 4127389941759 + 5497408998449834675230023541576565374247802780368536137105408*j
def auxA (j : Nat) : Nat := 13044590433214 + 17374527204977255269862790452390132540832561873757348778999808*j
def auxB (j : Nat) : Nat := 79335367405908 + 105669434879382906164602102899269078380194826294915914830708736*j
def auxI (j : Nat) : Nat := 20104440207273 + 26777777739398065106879380305714825765347060528276638361714688*j
def auxQ (j : Nat) : Nat := 858903073791 + 1144001791274222569209072622379597204334654279753570289975296*j
def term (j : Nat) : Nat := 616907 + 821678234986022501332043817791314604358242170799200323*j

def t (j : Nat) := 1178193516 + 2^190*j
def e (j : Nat) := 125957945 + 28697814*2^162*j

theorem historical (j : Nat) : orig j = 63484 + 73728*t j ∧
    t j % 1024 = 620 ∧ 3^15*t j + 6561*1884+1024 = 2^27*e j ∧
    piv j + 1 = 2^15*e j ∧ e j % 2 = 1 := by
  unfold orig t e piv
  simp only [Nat.reducePow,Nat.reduceMul,Nat.reduceAdd]
  omega

theorem origX (j : Nat) : Path (X (orig j)) 25 (X (piv j)) 13 128486974 "EOOEOOEOOEOEEEOEEEEOOOOEO" := by
  have b : Path 260597554833398 25 12382169825279 13 128486974 "EOOEOOEOOEOEEEOEEEEOOOOEO" := by unfold Path; decide +kernel
  have h := liftPath b (10344344900844749793918842433264586989426489074739314688*j)
  have lx : (X (orig j)) = 260597554833398 + 2^25 * (10344344900844749793918842433264586989426489074739314688*j) := by
    simp only [X,Y,orig,auxA,auxB,auxI,piv,auxQ,term]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (X (piv j)) = 12382169825279 + 3^13 * (10344344900844749793918842433264586989426489074739314688*j) := by
    simp only [X,Y,orig,auxA,auxB,auxI,piv,auxQ,term]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx, ly]
  exact h

theorem aX (j : Nat) : Path (X (auxA j)) 8 (X (piv j)) 4 260 "EEOOOOEE" := by
  have b : Path 39133771299644 8 12382169825279 4 260 "EEOOOOEE" := by unfold Path; decide +kernel
  have h := liftPath b (203607740683327210193704575613946865712881584458093931003904*j)
  have lx : (X (auxA j)) = 39133771299644 + 2^8 * (203607740683327210193704575613946865712881584458093931003904*j) := by
    simp only [X,Y,orig,auxA,auxB,auxI,piv,auxQ,term]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (X (piv j)) = 12382169825279 + 3^4 * (203607740683327210193704575613946865712881584458093931003904*j) := by
    simp only [X,Y,orig,auxA,auxB,auxI,piv,auxQ,term]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx, ly]
  exact h

theorem aY (j : Nat) : Path (Y (auxA j)) 18 (X (auxB j)) 11 889238 "EOOOOEEEOOOOEOOOEE" := by
  have b : Path 352203941696798 18 238006102217726 11 889238 "EOOOOEEEOOOOEOOOEE" := by unfold Path; decide +kernel
  have h := liftPath b (1789521158349555558343106621606954874429623300901216190464*j)
  have lx : (Y (auxA j)) = 352203941696798 + 2^18 * (1789521158349555558343106621606954874429623300901216190464*j) := by
    simp only [X,Y,orig,auxA,auxB,auxI,piv,auxQ,term]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (X (auxB j)) = 238006102217726 + 3^11 * (1789521158349555558343106621606954874429623300901216190464*j) := by
    simp only [X,Y,orig,auxA,auxB,auxI,piv,auxQ,term]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx, ly]
  exact h

theorem bY (j : Nat) : Path (Y (auxB j)) 21 (X (auxI j)) 10 2512528 "EEEEOOOOOOEEOEEOOEEEO" := by
  have b : Path 2142054919959536 21 60313320621821 10 2512528 "EEEEOOOOOOEEOEEOOEEEO" := by unfold Path; decide +kernel
  have h := liftPath b (1360452051994008286687973393573887403614645152074208116736*j)
  have lx : (Y (auxB j)) = 2142054919959536 + 2^21 * (1360452051994008286687973393573887403614645152074208116736*j) := by
    simp only [X,Y,orig,auxA,auxB,auxI,piv,auxQ,term]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (X (auxI j)) = 60313320621821 + 3^10 * (1360452051994008286687973393573887403614645152074208116736*j) := by
    simp only [X,Y,orig,auxA,auxB,auxI,piv,auxQ,term]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx, ly]
  exact h

theorem iY (j : Nat) : Path (Y (auxI j)) 147 (term j) 74 117172636421569880524949627928833010547698817 "OOOEOOOEOOEEEEOEEEOEOOOOOEEOEOEEOEEEOOEOEEOEEEOEOEOOOOEOOEOOEEOEOOEOOOOEOOOOEOEEEEOOOEOOEEOOOOEOEEEEEOOOOEEEOOOEEOEOEEOOEEEEOEEEEEOOEEOEOEEOEOEOOEE" := by
  have b : Path 542819885596391 147 616907 74 117172636421569880524949627928833010547698817 "OOOEOOOEOOEEEEOEEEOEOOOOOEEOEOEEOEEEOOEOEEOEEEOEOEOOOOEOOEOOEEOEOOEOOOOEOOOOEOEEEEOOOEOOEEOOOOEOEEEEEOOOOEEEOOOEEOEOEEOOEEEEOEEEEEOOEEOEOEEOEOEOOEE" := by unfold Path; decide +kernel
  have h := liftPath b (4052555153018976267*j)
  have lx : (Y (auxI j)) = 542819885596391 + 2^147 * (4052555153018976267*j) := by
    simp only [X,Y,orig,auxA,auxB,auxI,piv,auxQ,term]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (term j) = 616907 + 3^74 * (4052555153018976267*j) := by
    simp only [X,Y,orig,auxA,auxB,auxI,piv,auxQ,term]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx, ly]
  exact h

theorem pivY (j : Nat) : Path (Y (piv j)) 178 (term j) 95 251626307577399154249810631345130876336818661354217517 "OEOOEOOEOOEOOEOEEOEEOOOEOOOEEOEOEEOEOEOOOOOOOEOOEEOOOOOEOOOOOOEEEOOEEEOOOOOOOEOEEEEEOOEOOOEEEEEOOOOOEEEEEEEOOOOEOOEOEEEEEOEEEOEOOOOEOEEOOEEOOOEOEOEEEOOOOEOEEOEOEEEOOEEEOOEEEOEEEO" := by
  have b : Path 111439528427513 178 616907 95 251626307577399154249810631345130876336818661354217517 "OEOOEOOEOOEOOEOEEOEEOOOEOOOEEOEOEEOEOEOOOOOOOEOOEEOOOOOEOOOOOOEEEOOEEEOOOOOOOEOEEEEEOOEOOOEEEEEOOOOOEEEEEEEOOOOEOOEOEEEEEOEEEOEOOOOEOEEOOEEOOOEOEOEEEOOOOEOEEOEOEEEOOEEEOOEEEOEEEO" := by unfold Path; decide +kernel
  have h := liftPath b (387420489*j)
  have lx : (Y (piv j)) = 111439528427513 + 2^178 * (387420489*j) := by
    simp only [X,Y,orig,auxA,auxB,auxI,piv,auxQ,term]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (term j) = 616907 + 3^95 * (387420489*j) := by
    simp only [X,Y,orig,auxA,auxB,auxI,piv,auxQ,term]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx, ly]
  exact h

theorem qX (j : Nat) : Path (X (auxQ j)) 12 (Y (piv j)) 11 176123 "OOOOOOOOOOEO" := by
  have b : Path 2576709221375 12 111439528427513 11 176123 "OOOOOOOOOOEO" := by unfold Path; decide +kernel
  have h := liftPath b (837891936968424733307426237094431546143545615053884489728*j)
  have lx : (X (auxQ j)) = 2576709221375 + 2^12 * (837891936968424733307426237094431546143545615053884489728*j) := by
    simp only [X,Y,orig,auxA,auxB,auxI,piv,auxQ,term]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (piv j)) = 111439528427513 + 3^11 * (837891936968424733307426237094431546143545615053884489728*j) := by
    simp only [X,Y,orig,auxA,auxB,auxI,piv,auxQ,term]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx, ly]
  exact h

theorem origY (j : Nat) : Path (Y (orig j)) 13 (Y (auxQ j)) 4 5080 "EEEOEEEEOOOEE" := by
  have b : Path 2345377993500584 13 23190382992377 4 5080 "EEEOEEEEOOOEE" := by unfold Path; decide +kernel
  have h := liftPath b (381333930424740856403024207459865734778218093251190096658432*j)
  have lx : (Y (orig j)) = 2345377993500584 + 2^13 * (381333930424740856403024207459865734778218093251190096658432*j) := by
    simp only [X,Y,orig,auxA,auxB,auxI,piv,auxQ,term]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (auxQ j)) = 23190382992377 + 3^4 * (381333930424740856403024207459865734778218093251190096658432*j) := by
    simp only [X,Y,orig,auxA,auxB,auxI,piv,auxQ,term]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx, ly]
  exact h


theorem auxAOK (j : Nat) : LowRank (auxA j) ∧ Eligible0 (auxA j) ∧ auxA j % 73728 ≠ 63484 := by
  have ar : (auxA j+2) % 128 = 64 := by unfold auxA; omega
  refine ⟨⟨6,(auxA j+2)/64,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨q,hq⟩ := h
    unfold auxA at hq
    omega
  · intro h
    obtain ⟨q,hq⟩ := h
    unfold auxA at hq
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · unfold auxA at hi; omega
    · unfold auxA at hi; omega
  · unfold auxA
    omega

theorem auxBOK (j : Nat) : LowRank (auxB j) ∧ Eligible0 (auxB j) ∧ auxB j % 73728 ≠ 63484 := by
  have ar : (auxB j+2) % 4 = 2 := by unfold auxB; omega
  refine ⟨⟨1,(auxB j+2)/2,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨q,hq⟩ := h
    unfold auxB at hq
    omega
  · intro h
    obtain ⟨q,hq⟩ := h
    unfold auxB at hq
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · have hx : (9*a+1)%16=14 := by unfold auxB at hi; omega
      cases k with
      | zero => simp at he hp; omega
      | succ k =>
        have hd : 8 ∣ 2*4^(k+1)*c := ⟨4^k*c, by rw [Nat.pow_succ]; calc
          2 * (4^k * 4) * c = (2*4)*(4^k*c) := by ac_rfl
          _ = 8*(4^k*c) := by rfl⟩
        rw [← he] at hd
        obtain ⟨s,hs⟩ := hd
        omega
    · unfold auxB at hi; omega
  · unfold auxB
    omega

theorem auxIOK (j : Nat) : LowRank (auxI j) ∧ Eligible0 (auxI j) ∧ auxI j % 73728 ≠ 63484 := by
  have ar : (auxI j+2) % 2 = 1 := by unfold auxI; omega
  refine ⟨⟨0,(auxI j+2)/1,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨q,hq⟩ := h
    unfold auxI at hq
    omega
  · intro h
    obtain ⟨q,hq⟩ := h
    unfold auxI at hq
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · unfold auxI at hi; omega
    · have hd : 32 ∣ 32*4^k*c := ⟨4^k*c, by ac_rfl⟩
      rw [← he] at hd
      obtain ⟨s,hs⟩ := hd
      unfold auxI at hi
      omega
  · unfold auxI
    omega

theorem auxQOK (j : Nat) : LowRank (auxQ j) ∧ Eligible0 (auxQ j) ∧ auxQ j % 73728 ≠ 63484 := by
  have ar : (auxQ j+2) % 2 = 1 := by unfold auxQ; omega
  refine ⟨⟨0,(auxQ j+2)/1,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨q,hq⟩ := h
    unfold auxQ at hq
    omega
  · intro h
    obtain ⟨q,hq⟩ := h
    unfold auxQ at hq
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · unfold auxQ at hi; omega
    · unfold auxQ at hi; omega
  · unfold auxQ
    omega

theorem transfer (base : Outside) (j : Nat) : Transfer (orig j) := by
  obtain ⟨ra,ea,oa⟩ := auxAOK j
  obtain ⟨rb,eb,ob⟩ := auxBOK j
  obtain ⟨ri,ei,oi⟩ := auxIOK j
  obtain ⟨rq,eq,oq⟩ := auxQOK j
  intro hx
  have h : Converges (X (piv j)) := by simpa only [(origX j).1] using (converges_shift _ 25).mpr hx
  have xa : Converges (X (auxA j)) := (converges_shift _ 8).mp (by rwa [(aX j).1])
  have ya := base _ ra ea oa xa
  have xb : Converges (X (auxB j)) := by simpa only [(aY j).1] using (converges_shift _ 18).mpr ya
  have yb := base _ rb eb ob xb
  have xi : Converges (X (auxI j)) := by simpa only [(bY j).1] using (converges_shift _ 21).mpr yb
  have yi := base _ ri ei oi xi
  have k : Converges (term j) := by simpa only [(iY j).1] using (converges_shift _ 147).mpr yi
  have v : Converges (Y (piv j)) := (converges_shift _ 178).mp (by rwa [(pivY j).1])
  have xq : Converges (X (auxQ j)) := (converges_shift _ 12).mp (by rwa [(qX j).1])
  have yq := base _ rq eq oq xq
  exact (converges_shift _ 13).mp (by rwa [(origY j).1])
end Base0Reserve15Witness

