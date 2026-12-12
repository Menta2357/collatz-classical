import CollatzResidualBase0Direct27

/- The even branch reported by Nexo. The direction at clock 11 is reversed.
   Every path is lifted directly from an original endpoint. -/
namespace Base0Inversion95Even

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (Removed liftAffine)
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def r (t : Nat) := 10 + 16*t
def a (t : Nat) := 20975444 + 33554432*t
def b (t : Nat) := 22399071 + 35831808*t
def meet (t : Nat) := 26909237 + 43046721*t

theorem origin (t : Nat) :
    a t = 3924+2097152*r t ∧ b t = 4191+2239488*r t ∧
    b t%1024 = 95 ∧ r t%2 = 0 := by
  unfold a b r
  omega

theorem xAtInversion (t : Nat) :
    Path (X (a t)) 11 (Y (b t)) 9 38854 "EOOOOOOOOEO" := by
  have book : Path 62926334 11 604774937 9 38854 "EOOOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (a t) = 62926334+100663296*t by unfold X a; omega,
      show Y (b t) = 604774937+967458816*t by unfold Y b; omega]
  exact liftAffine (z:=49152) book (by decide) (by decide) t

theorem yAtInversion (t : Nat) :
    Path (Y (a t)) 11 (X (b t)) 5 3376 "EEEEOOOOOEE" := by
  have book : Path 566337008 11 67197215 5 3376 "EEEEOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a t) = 566337008+905969664*t by unfold Y a; omega,
      show X (b t) = 67197215+107495424*t by unfold X b; omega]
  exact liftAffine (z:=442368) book (by decide) (by decide) t

theorem xAtMeet (t : Nat) :
    Path (X (a t)) 25 (meet t) 15 48671446 "EOOOOOOOOEOOEOOEEOOEEEEEO" := by
  have book : Path 62926334 25 26909237 15 48671446 "EOOOOOOOOEOOEOOEEOOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (a t) = 62926334+100663296*t by unfold X a; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) t

theorem yAtMeet (t : Nat) :
    Path (Y (a t)) 25 (meet t) 13 45482800 "EEEEOOOOOEEOOOOOEOEEEOOEE" := by
  have book : Path 566337008 25 26909237 13 45482800 "EEEEOOOOOEEOOOOOEOEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a t) = 566337008+905969664*t by unfold Y a; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

theorem transfer (t : Nat) : Transfer (20975444+33554432*t) := by
  change Transfer (a t)
  intro hx
  have hz := (converges_shift _ 25).mpr hx
  rw [(xAtMeet t).1] at hz
  exact (converges_shift _ 25).mp (by rwa [(yAtMeet t).1])

theorem reverseAtInversion (t : Nat) : Converges (Y (b t)) → Converges (X (b t)) := by
  intro hy
  have hx : Converges (X (a t)) :=
    (converges_shift _ 11).mp (by rwa [(xAtInversion t).1])
  have hz := (converges_shift _ 11).mpr (show Converges (Y (a t)) from transfer t hx)
  rwa [(yAtInversion t).1] at hz

private theorem row20 (t : Nat) :
    Base0Direct27.Prefix (a t) (53+81*(122+65536*r t)) false := by
  rw [show a t=20+32*(122+65536*r t) by unfold a r; omega]
  exact Base0Direct27.Prefix.r05_20 _

private theorem uniqueRow {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (hit : i%32=20) :
    s=53+81*(i/32) := by
  cases pre <;> omega

-- The exact valuation is 4. Larger exponents would give 32 | s+1.
theorem notDirect (t : Nat) : ¬ Base0Direct27.Direct (a t) := by
  rintro ⟨s, rev, h, c, pre, entry, odd, phase⟩
  have row := uniqueRow pre (by unfold a; omega)
  rw [show a t/32=122+65536*r t by unfold a r; omega] at row
  by_cases hh : 5 ≤ h
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hh
    rw [hd, Nat.pow_add, Nat.mul_assoc] at entry
    omega
  have cases_h : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega
  rcases cases_h with h0|h1|h2|h3|h4 <;> subst h <;> omega

theorem eligibleIff (t : Nat) : Eligible0 (a t) ↔ t%3≠0 := by
  refine (Base0Direct27.prefixEligible_iff (row20 t)).trans ?_
  have eq : a t+1=20975445+33554432*t := by unfold a; omega
  rw [eq, Nat.dvd_iff_mod_eq_zero, Nat.add_mod 20975445 (33554432*t) 3,
    Nat.mul_mod 33554432 t 3, show (20975445 : Nat)%3=0 by decide,
    show (33554432 : Nat)%3=2 by decide, Nat.zero_add, Nat.mod_mod]
  omega

theorem fresh (t : Nat) (admission : t%3≠0) :
    LowRank (a t) ∧ Eligible0 (a t) ∧ ¬Removed (a t) ∧
      a t%32≠15 ∧ ¬Base0Direct27.Direct (a t) := by
  obtain ⟨low, _, _, outside⟩ := Base0Direct27.prefixExterior (row20 t)
  exact ⟨low, (eligibleIff t).mpr admission, outside, by unfold a; omega, notDirect t⟩

theorem freshWitness :
    LowRank 54529876 ∧ Eligible0 54529876 ∧ ¬Removed 54529876 ∧
    (54529876 : Nat)%32≠15 ∧ ¬Base0Direct27.Direct 54529876 :=
  fresh 1 (by decide)

end Base0Inversion95Even
