import P53N209Books

namespace P53Flex

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (IH U D Down weight rank)

set_option maxHeartbeats 3000000

private theorem flexL (t : Nat) (hD : t%8192≠5566) :
    FlexSafe (68451+314928*t) := by
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=2) (r:=0) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=3) (r:=2) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=2048) (r:=2047) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=32) (r:=15) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=2048) (r:=1585) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=196608) (r:=45) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=128) (r:=103) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=54) (r:=9) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=256) (r:=205) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=512) (r:=343) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=2048) (r:=443) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=2048) (r:=797) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=2048) (r:=1387) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=2048) (r:=1431) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=2048) (r:=1563) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=2048) (r:=1917) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=2048) (r:=683) (t:=t) (by decide)
  · exact P53Three.affineAvoid (b:=68451) (s:=314928) (m:=2048) (r:=1365) (t:=t) (by decide)
  · omega

private theorem dAt (t : Nat) (hD : t%8192=5566) : D (68451+314928*t) := by
  unfold D
  omega

private theorem rankAt (t : Nat) (hD : t%8192=5566) :
    rank (68451+314928*t) ≤ rank (7293269+33554432*t) := by
  have dphase : (68451+314928*t)%1179648=771 := by
    have hd := dAt t hD
    exact hd
  have lphase : (68451+314928*t)%2048=771 := by
    calc
      (68451+314928*t)%2048 = ((68451+314928*t)%1179648)%2048 :=
        (Nat.mod_mod_of_dvd _ (by decide)).symm
      _ = 771 := by rw [dphase]
  have wl : weight (68451+314928*t)=20 := by
    have na : (68451+314928*t)%2048≠683 := by omega
    have ng : (68451+314928*t)%2048≠1365 := by omega
    simp [weight,na,ng,dphase]
  have aphase : (7293269+33554432*t)%2048=341 := by omega
  have adphase : (7293269+33554432*t)%1179648≠771 := by
    intro h
    have p : (7293269+33554432*t)%2048=771 := by
      calc
        (7293269+33554432*t)%2048 = ((7293269+33554432*t)%1179648)%2048 :=
          (Nat.mod_mod_of_dvd _ (by decide)).symm
        _ = 771 := by rw [h]
    omega
  have wa : weight (7293269+33554432*t)=1 := by
    have na : (7293269+33554432*t)%2048≠683 := by omega
    have ng : (7293269+33554432*t)%2048≠1365 := by omega
    simp [weight,na,ng,adphase]
  unfold rank
  rw [wl,wa]
  omega

theorem transferN209 (t : Nat) (_hu : U (7293269+33554432*t))
    (ih : IH (7293269+33554432*t)) :
    Transfer (7293269+33554432*t) := by
  have hj : FlexSafe (865363+3981312*t) :=
    affineFlex 865363 3981312 t (by decide)
  have pl : Transfer (68451+314928*t) := by
    by_cases hd : t%8192=5566
    · exact payD ih (dAt t hd) (rankAt t hd)
    · exact payAffine t ih (flexL t hd) (by decide) (by decide)
  intro hx
  have h0 := (P53Three.meeting (N209P00 t) (N209P01 t)).mp hx
  have h1 := (P53Three.meeting (N209P02 t) (N209P03 t)).mp
    ((payAffine t ih hj (by decide) (by decide)) h0)
  exact (P53Three.meeting (N209P04 t) (N209P05 t)).mp (pl h1)

end P53Flex
