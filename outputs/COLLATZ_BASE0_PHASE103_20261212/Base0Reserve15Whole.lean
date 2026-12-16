import Base0Reserve15Witness

namespace Base0Reserve15Whole
open CollatzCharacterBridge.CoberturaInverted Base0Variable620 VecinosResiduals
open Base0Reserve15Witness (Outside)
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def orig (r : Nat) : Nat := 7701014411260 + 19791209299968*r
def piv (r : Nat) : Nat := 365910065151 + 940369969152*r
def aux (r : Nat) : Nat := 962626801404 + 2473901162496*r
def q (r : Nat) : Nat := 76145284095 + 195689447424*r
def src (r : Nat) : Nat := 2165910303161 + 5566277615616*r

def t (r : Nat) : Nat := 104451692 + 2^28*r
def e (r : Nat) : Nat := 11166689+28697814*r

theorem origX (r : Nat) : Path (X (orig r)) 25 (X (piv r)) 13 128486974 "EOOEOOEOOEOEEEOEEEEOOOOEO" := by
  have b : Path 23103043233782 25 1097730195455 13 128486974 "EOOEOOEOOEOEEEOEEEEOOOOEO" := by unfold Path; decide +kernel
  have h := liftPath b (1769472*r)
  have lx : (X (orig r)) = 23103043233782 + 2^25 * (1769472*r) := by
    simp only [X,Y,orig,piv,aux,q,src]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (X (piv r)) = 1097730195455 + 3^13 * (1769472*r) := by
    simp only [X,Y,orig,piv,aux,q,src]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx, ly]
  exact h

theorem left (r : Nat) : Path (src r) 20 (X (piv r)) 12 7237079 "OEOOEOEEEEOOOOOOOOEE" := by
  have b : Path 2165910303161 20 1097730195455 12 7237079 "OEOOEOEEEEOOOOOOOOEE" := by unfold Path; decide +kernel
  have h := liftPath b (5308416*r)
  have lx : (src r) = 2165910303161 + 2^20 * (5308416*r) := by
    simp only [X,Y,orig,piv,aux,q,src]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (X (piv r)) = 1097730195455 + 3^12 * (5308416*r) := by
    simp only [X,Y,orig,piv,aux,q,src]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx, ly]
  exact h

theorem auxX (r : Nat) : Path (X (aux r)) 2 (src r) 1 2 "EO" := by
  have b : Path 2887880404214 2 2165910303161 1 2 "EO" := by unfold Path; decide +kernel
  have h := liftPath b (1855425871872*r)
  have lx : (X (aux r)) = 2887880404214 + 2^2 * (1855425871872*r) := by
    simp only [X,Y,orig,piv,aux,q,src]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (src r) = 2165910303161 + 3^1 * (1855425871872*r) := by
    simp only [X,Y,orig,piv,aux,q,src]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx, ly]
  exact h

theorem right (r : Nat) : Path (Y (aux r)) 22 (Y (piv r)) 13 275300744 "EEEOEEEEEOOOOOOOOOOOEO" := by
  have b : Path 25990923637928 22 9879571759097 13 275300744 "EEEOEEEEEOOOOOOOOOOOEO" := by unfold Path; decide +kernel
  have h := liftPath b (15925248*r)
  have lx : (Y (aux r)) = 25990923637928 + 2^22 * (15925248*r) := by
    simp only [X,Y,orig,piv,aux,q,src]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (piv r)) = 9879571759097 + 3^13 * (15925248*r) := by
    simp only [X,Y,orig,piv,aux,q,src]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx, ly]
  exact h

theorem qX (r : Nat) : Path (X (q r)) 12 (Y (piv r)) 11 176123 "OOOOOOOOOOEO" := by
  have b : Path 228435852287 12 9879571759097 11 176123 "OOOOOOOOOOEO" := by unfold Path; decide +kernel
  have h := liftPath b (143327232*r)
  have lx : (X (q r)) = 228435852287 + 2^12 * (143327232*r) := by
    simp only [X,Y,orig,piv,aux,q,src]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (piv r)) = 9879571759097 + 3^11 * (143327232*r) := by
    simp only [X,Y,orig,piv,aux,q,src]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx, ly]
  exact h

theorem origY (r : Nat) : Path (Y (orig r)) 13 (Y (q r)) 4 5080 "EEEOEEEEOOOEE" := by
  have b : Path 207927389104040 13 2055922670585 4 5080 "EEEOEEEEOOOEE" := by unfold Path; decide +kernel
  have h := liftPath b (65229815808*r)
  have lx : (Y (orig r)) = 207927389104040 + 2^13 * (65229815808*r) := by
    simp only [X,Y,orig,piv,aux,q,src]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  have ly : (Y (q r)) = 2055922670585 + 3^4 * (65229815808*r) := by
    simp only [X,Y,orig,piv,aux,q,src]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  rw [lx, ly]
  exact h

theorem historical (r : Nat) : orig r = 63484 + 73728*t r ∧
    t r % 1024 = 620 ∧ 3^15*t r + 6561*1884+1024 = 2^27*e r ∧
    piv r + 1 = 2^15*e r ∧ e r % 2 = 1 := by
  unfold orig t e piv
  simp only [Nat.reducePow,Nat.reduceMul,Nat.reduceAdd]
  omega

theorem auxOK (r : Nat) : LowRank (aux r) ∧ Eligible0 (aux r) ∧ aux r % 73728 ≠ 63484 := by
  have ar : (aux r+2) % 4 = 2 := by unfold aux; omega
  refine ⟨⟨1,(aux r+2)/2,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold aux at hn
    omega
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold aux at hn
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · have hx : (9*a+1)%64=56 := by unfold aux at hi; omega
      cases k with
      | zero => simp at he hp; omega
      | succ k =>
        cases k with
        | zero => simp at he hp; omega
        | succ k =>
          have hd : 32 ∣ 2*4^(k+1+1)*c := ⟨4^k*c, by rw [Nat.pow_succ,Nat.pow_succ]; calc
             2 * (4^k * 4 * 4) * c = (2*4*4) * (4^k*c) := by ac_rfl
             _ = 32 * (4^k*c) := by rfl⟩
          rw [← he] at hd
          obtain ⟨s,hs⟩ := hd
          omega
    · unfold aux at hi; omega
  · unfold aux; omega

theorem qOK (r : Nat) : LowRank (q r) ∧ Eligible0 (q r) ∧ q r % 73728 ≠ 63484 := by
  have ar : (q r+2) % 2 = 1 := by unfold q; omega
  refine ⟨⟨0,(q r+2)/1,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold q at hn
    omega
  · intro h
    obtain ⟨n,hn⟩ := h
    unfold q at hn
    omega
  · rintro (⟨a,k,c,hi,he,hp⟩ | ⟨a,k,c,hi,he,hp⟩)
    · unfold q at hi; omega
    · unfold q at hi; omega
  · unfold q; omega

theorem aux_smaller (r : Nat) : 0 < aux r ∧ aux r < orig r ∧ 0 < q r ∧ q r < orig r := by
  unfold aux q orig
  omega

theorem transfer (base : Outside) (r : Nat) : Transfer (orig r) := by
  obtain ⟨ra,ea,oa⟩ := auxOK r
  obtain ⟨rq,eq,oq⟩ := qOK r
  intro hx
  have vX : Converges (X (piv r)) := by simpa only [(origX r).1] using (converges_shift _ 25).mpr hx
  have hs : Converges (src r) := (converges_shift _ 20).mp (by rwa [(left r).1])
  have ha : Converges (X (aux r)) := (converges_shift _ 2).mp (by rwa [(auxX r).1])
  have ya := base _ ra ea oa ha
  have vY : Converges (Y (piv r)) := by simpa only [(right r).1] using (converges_shift _ 22).mpr ya
  have xq : Converges (X (q r)) := (converges_shift _ 12).mp (by rwa [(qX r).1])
  have yq := base _ rq eq oq xq
  exact (converges_shift _ 13).mp (by rwa [(origY r).1])

theorem witness_subsumed (j : Nat) : Base0Reserve15Witness.orig j = orig (4+2^162*j) := by
  unfold Base0Reserve15Witness.orig orig
  simp only [Nat.reducePow,Nat.reduceMul]
  omega
end Base0Reserve15Whole
