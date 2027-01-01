import Base0Rank1_128

namespace Base0Anchor45

open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def L (t : Nat) := 377 + 3^13*t
def S (t : Nat) := 5 + 3^9*t
def I (t : Nat) : Prop := Converges (L t) → Converges (S t)

private theorem conv_of_path {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

theorem anchor_two {x k o B : Nat} {w : String}
    (p : Path x k 2 o B w) : Converges x := by
  exact (conv_of_path p).mpr ⟨1, by decide⟩

private theorem eo_step (d z : Nat) :
    Path (2+d*(4*z)) 2 (2+d*(3*z)) 1 2 "EO" := by
  have base : Path 2 2 2 1 2 "EO" := by
    unfold Path
    decide +kernel
  rw [show 2+d*(4*z)=2+4*(d*z) by ac_rfl,
      show 2+d*(3*z)=2+3*(d*z) by ac_rfl]
  exact liftAffine (z:=1) base (by decide) (by decide) (d*z)

private theorem bridge {x4 x3 d z k o B : Nat} {w : String}
    (p4 : Path x4 k (2+d*(4*z)) o B w)
    (p3 : Path x3 k (2+d*(3*z)) o B w) :
    Converges x4 ↔ Converges x3 := by
  exact (conv_of_path p4).trans
    ((conv_of_path (eo_step d z)).trans (conv_of_path p3).symm)

private theorem implication_congr {a b c d : Prop}
    (ha : a ↔ c) (hb : b ↔ d) : (a → b) ↔ (c → d) := by
  constructor
  · intro f hc
    exact hb.mp (f (ha.mpr hc))
  · intro f ha0
    exact hb.mpr (f (ha.mp ha0))

theorem L0_base :
    Path (L 0) 41 2 21 454493353573
      "OEOOEOOOOOOEEOOOOEEEOEOEOEEEOEEOOOEEEEOEE" := by
  unfold L Path
  decide +kernel

theorem S0_base : Path (S 0) 3 2 1 1 "OEE" := by
  unfold S Path
  decide +kernel

theorem L121_base :
    Path (L 121) 52 2 16 702907364976332
      "EEOEEOEEEOEOEEOOOEOEEEEEEOEOOEEEOEEEEEOEEEEOOEEEEOEE" := by
  unfold L Path
  decide +kernel

theorem S121_base :
    Path (S 121) 33 2 8 1553876656
      "EEEEOEEEEOOEEEOEEEEEEEEOOOEEEEOEE" := by
  unfold S Path
  decide +kernel

theorem L0_lift (q : Nat) :
    Path (L (2^41*q)) 41 (2+3^34*q) 21 454493353573
      "OEOOEOOOOOOEEOOOOEEEOEOEOEEEOEEOOOEEEEOEE" := by
  have base : Path 377 41 2 21 454493353573
      "OEOOEOOOOOOEEOOOOEEEOEOEOEEEOEEOOOEEEEOEE" := by
    simpa [L] using L0_base
  rw [show L (2^41*q)=377+(2^41*1594323)*q by unfold L; omega,
      show 2+3^34*q=2+(3^21*1594323)*q by omega]
  exact liftAffine (z:=1594323) base (by decide) (by decide) q

theorem S0_lift (q : Nat) :
    Path (S (2^41*q)) 3 (2+(2^38*3^10)*q) 1 1 "OEE" := by
  have base : Path 5 3 2 1 1 "OEE" := by simpa [S] using S0_base
  rw [show S (2^41*q)=5+(2^3*5410421842378752)*q by unfold S; omega,
      show 2+(2^38*3^10)*q=2+(3*5410421842378752)*q by omega]
  exact liftAffine (z:=5410421842378752) base (by decide) (by decide) q

theorem L121_lift (q : Nat) :
    Path (L (121+2^52*q)) 52 (2+3^29*q) 16 702907364976332
      "EEOEEOEEEOEOEEOOOEOEEEEEEOEOOEEEOEEEEEOEEEEOOEEEEOEE" := by
  have base : Path 192913460 52 2 16 702907364976332
      "EEOEEOEEEOEOEEOOOEOEEEEEEOEOOEEEOEEEEEOEEEEOOEEEEOEE" := by
    simpa [L] using L121_base
  rw [show L (121+2^52*q)=192913460+(2^52*1594323)*q by unfold L; omega,
      show 2+3^29*q=2+(3^16*1594323)*q by omega]
  exact liftAffine (z:=1594323) base (by decide) (by decide) q

theorem S121_lift (q : Nat) :
    Path (S (121+2^52*q)) 33 (2+(2^19*3^17)*q) 8 1553876656
      "EEEEOEEEEOOEEEOEEEEEEEEOOOEEEEOEE" := by
  have base : Path 2381648 33 2 8 1553876656
      "EEEEOEEEEOOEEEOEEEEEEEEOOOEEEEOEE" := by
    simpa [S] using S121_base
  rw [show S (121+2^52*q)=2381648+(2^33*10319560704)*q by unfold S; omega,
      show 2+(2^19*3^17)*q=2+(3^8*10319560704)*q by omega]
  exact liftAffine (z:=10319560704) base (by decide) (by decide) q

theorem both0 : Converges (L 0) ∧ Converges (S 0) :=
  ⟨anchor_two L0_base, anchor_two S0_base⟩

theorem both121 : Converges (L 121) ∧ Converges (S 121) :=
  ⟨anchor_two L121_base, anchor_two S121_base⟩

theorem I0 : I 0 := fun _ => both0.2
theorem I121 : I 121 := fun _ => both121.2

theorem L0_equiv (z : Nat) :
    Converges (L (2^41*(4*z))) ↔ Converges (L (2^41*(3*z))) := by
  exact bridge (d:=3^34) (L0_lift (4*z)) (L0_lift (3*z))

theorem S0_equiv (z : Nat) :
    Converges (S (2^41*(4*z))) ↔ Converges (S (2^41*(3*z))) := by
  exact bridge (d:=2^38*3^10) (S0_lift (4*z)) (S0_lift (3*z))

theorem L121_equiv (z : Nat) :
    Converges (L (121+2^52*(4*z))) ↔
      Converges (L (121+2^52*(3*z))) := by
  exact bridge (d:=3^29) (L121_lift (4*z)) (L121_lift (3*z))

theorem S121_equiv (z : Nat) :
    Converges (S (121+2^52*(4*z))) ↔
      Converges (S (121+2^52*(3*z))) := by
  exact bridge (d:=2^19*3^17) (S121_lift (4*z)) (S121_lift (3*z))

theorem I0_equiv (z : Nat) :
    I (2^41*(4*z)) ↔ I (2^41*(3*z)) :=
  implication_congr (L0_equiv z) (S0_equiv z)

theorem I121_equiv (z : Nat) :
    I (121+2^52*(4*z)) ↔ I (121+2^52*(3*z)) :=
  implication_congr (L121_equiv z) (S121_equiv z)

theorem descent0 (z : Nat) (positive : 0<z) :
    2^41*(3*z) < 2^41*(4*z) := by
  omega

theorem descent121 (z : Nat) (positive : 0<z) :
    121+2^52*(3*z) < 121+2^52*(4*z) := by
  omega

private theorem reduce_parameter (P : Nat → Prop)
    (zeroBase : P 0)
    (step : ∀ z, P (4*z) ↔ P (3*z))
    (oddBase : ∀ q, q%2=1 → P q)
    (doubleBase : ∀ q, q%2=1 → P (2*q)) :
    ∀ q, P q := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases zero : q=0
    · subst q
      exact zeroBase
    by_cases odd : q%2=1
    · exact oddBase q odd
    by_cases two : q%4=2
    · have hodd : (q/2)%2=1 := by omega
      rw [show q=2*(q/2) by omega]
      exact doubleBase (q/2) hodd
    · have multiple : q%4=0 := by omega
      have small : 3*(q/4)<q := by omega
      rw [show q=4*(q/4) by omega]
      exact (step (q/4)).mpr (ih (3*(q/4)) small)

theorem reduce0
    (oddBase : ∀ q, q%2=1 → I (2^41*q))
    (doubleBase : ∀ q, q%2=1 → I (2^42*q)) :
    ∀ q, I (2^41*q) := by
  apply reduce_parameter (P:=fun q => I (2^41*q))
  · simpa using I0
  · exact I0_equiv
  · exact oddBase
  · intro q odd
    rw [show 2^41*(2*q)=2^42*q by omega]
    exact doubleBase q odd

theorem reduce121
    (oddBase : ∀ q, q%2=1 → I (121+2^52*q))
    (doubleBase : ∀ q, q%2=1 → I (121+2^53*q)) :
    ∀ q, I (121+2^52*q) := by
  apply reduce_parameter (P:=fun q => I (121+2^52*q))
  · simpa using I121
  · exact I121_equiv
  · exact oddBase
  · intro q odd
    rw [show 121+2^52*(2*q)=121+2^53*q by omega]
    exact doubleBase q odd

end Base0Anchor45
