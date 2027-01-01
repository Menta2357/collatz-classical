import CollatzResidualBase0Rank0A11443

namespace Base0A11Cut205

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def a (t : Nat) := 205+256*t
def b (t : Nat) := 115+144*t
def Removed205 (i : Nat) : Prop := ∃ t, i=a t

/-- The exact parent exterior with the single 205 modulo 256 cylinder cut out. -/
def Remaining0 : Prop :=
  ∀ i, CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i →
    ¬CollatzResidualBase0Rank0A11Favorable.Removed i →
    i%2048≠443 → ¬Removed205 i → Transfer i

theorem support_iff (i : Nat) : Removed205 i ↔ i%256=205 := by
  constructor
  · rintro ⟨t,rfl⟩
    unfold a
    omega
  · intro phase
    refine ⟨i/256,?_⟩
    unfold a
    omega

theorem price (t : Nat) : 0 < b t ∧ b t < a t := by
  unfold a b
  omega

private theorem qOriginPhase (q : Nat) : Base0K1L15.a q%32=17 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

private theorem noCylinder45 {i : Nat} (phase : i%196608≠45) : ¬Excluded i := by
  intro hit
  rcases hit with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ <;>
    (unfold Base0Return45.originalA at eq; omega)

private theorem priorB (t : Nat) (direct : ¬Base0Direct27.Direct (b t)) :
    CollatzResidualBase0Rank0A11Favorable.PriorAdmitted (b t) := by
  have phase : b t%16=3 := by unfold b; omega
  have ternary : b t%3=1 := by unfold b; omega
  have odd : b t%2=1 := by omega
  have no17 : b t%32≠17 := by omega
  have no54 : b t%54≠9 := by omega
  have eligible : Eligible0 (b t) := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨k,eq⟩; omega
    · rintro ⟨k,eq⟩; omega
    · rintro (⟨c,k,d,eq,_,_⟩ | ⟨c,k,d,eq,_,_⟩) <;> omega
  refine ⟨odd,eligible,by omega,direct,noCylinder45 (by omega),by omega,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun hit => no17 (Base0K1FirstCut.retired_phase hit)
  · exact fun hit => no17 (Base0K1Q0.removed_phase hit)
  · exact fun hit => no17 (Base0K1Q3.removed_phase hit)
  · exact fun hit => no17 (Base0K1Q6.removed_phase hit)
  · exact fun hit => no17 (Base0K1L15.direct17_phase hit)
  · exact fun hit => no17 (Base0K1L15.removed_phase hit)
  · exact fun hit => no17 (Base0K1L15Odds.removed_phase hit)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩; exact no17 (by rw [eq]; exact qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩; exact no17 (by rw [eq]; exact qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩; exact no17 (by rw [eq]; exact qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩; exact no17 (by rw [eq]; exact qOriginPhase q)
  · exact fun hit => no17 (Base0K1Q9.removedPhase hit)
  · exact fun hit => no17 (Base0Reserve15.removedPhase hit)
  · exact fun hit => no17 (Base0Corte58Q12.removed58Phase hit)
  · exact fun hit => no17 (Base0Corte58Q12.removedQ12Phase hit)
  · exact fun hit => no17 (Base0Q12H5H4R0.removedPhase hit)
  · exact fun hit => no17 (Base0Q12H4RPos.removedPhase hit)
  · exact fun hit => no17 (Base0Q12H3_52.removedPhase hit)
  · intro p eq
    unfold Base0Lift59Direct.a59 at eq
    simp only [Nat.reducePow] at eq
    omega
  · intro n eq
    unfold Base0Lift1Direct.a1 at eq
    omega
  · rintro ⟨n,eq⟩
    unfold CollatzResidualBase0Rank0Phase63.a at eq
    omega
  · rintro ⟨n,eq⟩
    unfold CollatzResidualBase0Rank0Phase117.a at eq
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

theorem aX (t : Nat) :
    Path (X (a t)) 8 (587+729*t) 5 341 "OEOOOOEE" := by
  have book : Path 617 8 587 5 341 "OEOOOOEE" := by unfold Path; decide +kernel
  rw [show X (a t)=617+768*t by unfold X a; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) t

theorem bX (t : Nat) :
    Path (X (b t)) 4 (587+729*t) 3 23 "OOEO" := by
  have book : Path 347 4 587 3 23 "OOEO" := by unfold Path; decide +kernel
  rw [show X (b t)=347+432*t by unfold X b; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

theorem aY (t : Nat) :
    Path (Y (a t)) 4 (3125+3888*t) 2 5 "OOEE" := by
  have book : Path 5555 4 3125 2 5 "OOEE" := by unfold Path; decide +kernel
  rw [show Y (a t)=5555+6912*t by unfold Y a; omega]
  exact liftAffine (z:=432) book (by decide) (by decide) t

theorem bY (t : Nat) :
    Path (Y (b t)) 0 (3125+3888*t) 0 0 "" := by
  have book : Path 3125 0 3125 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (b t)=3125+3888*t by unfold Y b; omega]
  exact liftAffine (z:=3888) book (by decide) (by decide) t

theorem transferViaB (t : Nat) (pb : Transfer (b t)) : Transfer (a t) := by
  intro hx
  have hb := (meeting (aX t) (bX t)).mp hx
  exact (meeting (bY t) (aY t)).mp (pb hb)

theorem payB (rem : Remaining0) (t : Nat) : Transfer (b t) := by
  by_cases direct : Base0Direct27.Direct (b t)
  · exact Base0Direct27.transfer _ direct
  by_cases favorable : CollatzResidualBase0Rank0A11Favorable.Removed (b t)
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved favorable
  have no443 : b t%2048≠443 := by unfold b; omega
  have no205 : ¬Removed205 (b t) := by
    rw [support_iff]
    unfold b
    omega
  exact rem _ (priorB t direct) favorable no443 no205

theorem transferFamily (rem : Remaining0) (t : Nat) : Transfer (a t) :=
  transferViaB t (payB rem t)

theorem restore (rem : Remaining0) :
    CollatzResidualBase0Rank0A11443.Remaining0 := by
  intro i admitted noFavor no443
  by_cases hit : Removed205 i
  · rcases hit with ⟨t,rfl⟩
    exact transferFamily rem t
  · exact rem i admitted noFavor no443 hit

theorem fresh973 :
    CollatzResidualBase0Rank0A11Favorable.PriorAdmitted 973 ∧
    ¬CollatzResidualBase0Rank0A11Favorable.Removed 973 ∧
    973%2048≠443 ∧ Removed205 973 := by
  obtain ⟨admitted,noFavor,no443⟩ := CollatzResidualBase0Rank0A11443.pending973
  exact ⟨admitted,noFavor,no443,(support_iff 973).mpr (by decide)⟩

end Base0A11Cut205
