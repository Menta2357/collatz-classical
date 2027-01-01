import Gap3PrincipalAfterHeight
import R370Y58Complement

namespace R370Y58ComplementRebase
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted

abbrev Prior := Gap3PrincipalAfterHeight.Updated
abbrev Cut := R370Y58Complement.Cut
def Updated (i : Nat) : Prop := Prior i ∨ Cut i
def Remaining : Prop := Rest Updated

theorem supportResidue (i : Nat) (s : Gap3PrincipalAfterHeight.Support i) :
    i % 262144 = 29693 := by
  obtain ⟨v,a,z,t,eq,_,_⟩ := s
  simp only [NexoPhase1021Gap15Direct.O, Prog.at] at eq
  omega

theorem originFresh (h r z : Nat) (hp : 1 ≤ h) (hz : R370Y58Complement.Terminal z)
    (g : R370Y58Complement.Guard h r z) :
    LiveNow (R370Y58Height.a.at (4*r)) ∧ ¬Prior (R370Y58Height.a.at (4*r)) := by
  have H := R370Y58Complement.originFresh h r z hp hz g
  refine ⟨H.1, ?_⟩
  rintro (old | added)
  · exact H.2 old
  · have x := supportResidue _ added.1
    rw [R370Y58HeightJob106.originResidue] at x
    contradiction

theorem sourceRetained (w : Nat) :
    LiveNow (R370Y58Height.j.at w) ∧ ¬Updated (R370Y58Height.j.at w) := by
  have H := R370Y58Complement.sourceRetained w
  refine ⟨H.1, ?_⟩
  rintro ((old | added) | cut)
  · exact H.2 (.inl old)
  · have x := supportResidue _ added.1
    have y := congrArg (fun n : Nat => n % 2048) x
    change (R370Y58Height.j.at w % 262144) % 2048 = 29693 % 2048 at y
    rw [Nat.mod_mod_of_dvd _ (by decide : 2048 ∣ 262144), R370Y58Height.jPhase] at y
    contradiction
  · exact H.2 (.inr cut)

theorem remaining_iff : Gap3PrincipalAfterHeight.Remaining ↔ Remaining := by
  constructor
  · exact fun rem i live outside => rem i live (fun hit => outside (.inl hit))
  · intro ext i live outside
    by_cases hit : Cut i
    · obtain ⟨h,r,z,_,hz,g,rfl⟩ := hit
      have H := sourceRetained (4*r)
      exact R370Y58Complement.transfer h r z hz g (ext _ H.1 H.2)
    · exact ext i live (fun H => H.elim outside hit)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  Gap3PrincipalAfterHeight.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Cut i := by
  constructor
  · rintro ⟨_,notOld,old|hit⟩
    · exact (notOld old).elim
    · exact hit
  · rintro ⟨h,r,z,hp,hz,g,rfl⟩
    have H := originFresh h r z hp hz g
    exact ⟨H.1,H.2,.inr ⟨h,r,z,hp,hz,g,rfl⟩⟩

theorem witness :
    LiveNow 3081275607804113058813 ∧ ¬Prior 3081275607804113058813 ∧
      Updated 3081275607804113058813 :=
  (exact_delta _).mpr ((R370Y58Complement.exact_delta _).mp R370Y58Complement.witness)

end R370Y58ComplementRebase
