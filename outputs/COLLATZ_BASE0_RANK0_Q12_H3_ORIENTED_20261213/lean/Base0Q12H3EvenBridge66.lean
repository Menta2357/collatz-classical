import CollatzResidualBase0Rank0Q12H4H3_52

namespace Base0Q12H3Even

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals TerrasClock
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def big (z : Nat) := 89442+186773283746309210112*z
def b (z : Nat) := 8385+17509995351216488448*z
def d (z : Nat) := 80595+168285760985348702208*z

theorem bigX (z : Nat) :
    Path (X (big z)) 8 (9434+19698744770118549504*z) 2 152
      "EEEOEEEO" := by
  have book : Path 268328 8 9434 2 152
      "EEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (big z)=268328+560319851238927630336*z by
    unfold X big; omega]
  exact liftAffine (z:=2188749418902061056) book (by decide) (by decide) z

theorem bX (z : Nat) :
    Path (X (b z)) 3 (9434+19698744770118549504*z) 1 1
      "OEE" := by
  have book : Path 25157 3 9434 1 1
      "OEE" := by
    unfold Path
    decide +kernel
  rw [show X (b z)=25157+52529986053649465344*z by
    unfold X b; omega]
  exact liftAffine (z:=6566248256706183168) book (by decide) (by decide) z

theorem bY (z : Nat) :
    Path (Y (b z)) 24 (64550+134780624734481547264*z) 14 33366665
      "OOOOEOOEOOEEOOEEOEEEOOEO" := by
  have book : Path 226415 24 64550 14 33366665
      "OOOOEOOEOOEEOOEEOEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (b z)=226415+472769874482845188096*z by
    unfold Y b; omega]
  exact liftAffine (z:=28179280429056) book (by decide) (by decide) z

theorem dX (z : Nat) :
    Path (X (d z)) 13 (64550+134780624734481547264*z) 7 5431
      "OOEOOEOEEOOEE" := by
  have book : Path 241787 13 64550 7 5431
      "OOEOOEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (d z)=241787+504857282956046106624*z by
    unfold X d; omega]
  exact liftAffine (z:=61628086298345472) book (by decide) (by decide) z

theorem dY (z : Nat) :
    Path (Y (d z)) 9 (38252+79869999842655731712*z) 2 259
      "OEEEEEEEO" := by
  have book : Path 2176085 9 38252 2 259
      "OEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (d z)=2176085+4543715546604414959616*z by
    unfold Y d; omega]
  exact liftAffine (z:=8874444426961747968) book (by decide) (by decide) z

theorem bigY (z : Nat) :
    Path (Y (big z)) 25 (38252+79869999842655731712*z) 12 118564150
      "EOEEEEOEOEEEOOOOEOEOOOOEE" := by
  have book : Path 2414954 25 38252 12 118564150
      "EOEEEEOEOEEEOOOOEOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (big z)=2414954+5042878661150348673024*z by
    unfold Y big; omega]
  exact liftAffine (z:=150289495621632) book (by decide) (by decide) z


def CleanOdd : Prop :=
  ∀ i, i%2=1 → ¬3 ∣ i+1 → ¬8192 ∣ i+1 → i%32≠15 →
    i%196608≠45 → (∀ z, i≠Base0Corte58Q12.aQ z) → Transfer i

theorem bigEq (z : Nat) : big z=2*Base0Corte58Q12.aQ z := by
  unfold big Base0Corte58Q12.aQ
  omega

theorem prices (z : Nat) :
    0<b z ∧ b z<big z ∧ 0<d z ∧ d z<big z := by
  unfold b d big
  omega

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

theorem bridgeWith (z : Nat) (payB : Transfer (b z))
    (payD : Transfer (d z)) : Transfer (big z) := by
  intro hx
  have hbX := (meeting (bigX z) (bX z)).mp hx
  have hbY := payB hbX
  have hdX := (meeting (bY z) (dX z)).mp hbY
  have hdY := payD hdX
  exact (meeting (dY z) (bigY z)).mp hdY

private theorem bAdmitted (z : Nat) :
    b z%2=1 ∧ ¬3 ∣ b z+1 ∧ ¬8192 ∣ b z+1 ∧
    b z%32≠15 ∧ b z%196608≠45 ∧
    (∀ q, b z≠Base0Corte58Q12.aQ q) := by
  have phase : b z%128=65 := by unfold b; omega
  have ternary : b z%3=0 := by unfold b; omega
  refine ⟨by omega, ?_, ?_, by omega, by omega, ?_⟩
  · rintro ⟨q,eq⟩
    omega
  · rintro ⟨q,eq⟩
    omega
  · intro q eq
    have aPhase : (Base0Corte58Q12.aQ q)%32=17 := by
      unfold Base0Corte58Q12.aQ
      omega
    omega

private theorem dAdmitted (z : Nat) :
    d z%2=1 ∧ ¬3 ∣ d z+1 ∧ ¬8192 ∣ d z+1 ∧
    d z%32≠15 ∧ d z%196608≠45 ∧
    (∀ q, d z≠Base0Corte58Q12.aQ q) := by
  have phase : d z%128=83 := by unfold d; omega
  have ternary : d z%3=0 := by unfold d; omega
  refine ⟨by omega, ?_, ?_, by omega, by omega, ?_⟩
  · rintro ⟨q,eq⟩
    omega
  · rintro ⟨q,eq⟩
    omega
  · intro q eq
    have aPhase : (Base0Corte58Q12.aQ q)%32=17 := by
      unfold Base0Corte58Q12.aQ
      omega
    omega

theorem bridgeClean (clean : CleanOdd) (z : Nat) : Transfer (big z) := by
  obtain ⟨bo,bt,br,b15,b45,bq⟩ := bAdmitted z
  obtain ⟨dOdd,dt,dr,d15,d45,dq⟩ := dAdmitted z
  exact bridgeWith z (clean (b z) bo bt br b15 b45 bq)
    (clean (d z) dOdd dt dr d15 d45 dq)

end Base0Q12H3Even
