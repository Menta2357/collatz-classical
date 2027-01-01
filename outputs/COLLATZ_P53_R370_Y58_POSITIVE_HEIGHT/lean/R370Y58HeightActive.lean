import Job106Phase1021Gap3HeightDelta
import R370Y58HeightBase
import R370Y58HeightLastCuts
import R370Y58HeightOriginHistory
import R370Y58HeightSourceHistory
import R370Y58HeightPhysical
import R370Y58232Active

namespace R370Y58HeightFinish
open CentralBridge Phase85Unweighted

private def outsideGap (p : Prog) (g : NexoPhase1021Gap6Direct.Row) : Bool :=
  let q := NexoPhase1021Gap6Direct.O g
  decide (p.d % q.d = 0 ∧ p.a % q.d ≠ q.a % q.d)

private theorem gapFree (p : Prog)
    (ok : NexoPhase1021Gap6Direct.bank.all (outsideGap p) = true)
    (v : Nat) (old : ¬Job99WholeEvenRest28Delta1021.Updated (p.at v)) :
    ¬Job100Phase1021Gap6Delta.Updated (p.at v) := by
  rintro (prev | ⟨⟨g, hg, w, eq⟩, _, _⟩)
  · exact old prev
  · have H : p.d % (NexoPhase1021Gap6Direct.O g).d = 0 ∧
        p.a % (NexoPhase1021Gap6Direct.O g).d ≠
          (NexoPhase1021Gap6Direct.O g).a % (NexoPhase1021Gap6Direct.O g).d :=
      of_decide_eq_true (List.all_eq_true.mp ok g hg)
    exact R370Y58Height.affineDisjoint p (NexoPhase1021Gap6Direct.O g) _
      H.1 (Nat.mod_self _) H.2 v w eq

theorem originFresh (t : Nat) :
    LiveNow (R370Y58Height.a.at t) ∧ ¬Job103Phase1021Gap15Delta.Updated (R370Y58Height.a.at t) :=
  ⟨R370Y58Height.originLive t, R370Y58Height.originOutsideUpdated t
    (gapFree R370Y58Height.a (by decide +kernel) t (R370Y58HeightOriginHistory.after99 t).2)⟩

private theorem phaseOff (t : Nat) (p : Prog) (hp : p.a % 2048 = 1021)
    (hd : p.d % 2048 = 0) (u : Nat) : R370Y58Height.j.at t ≠ p.at u := by
  have hn := R370Y58Height.jPhase t
  intro eq
  rw [eq] at hn
  have h : p.at u % 2048 = 1021 := by
    unfold Prog.at
    rw [Nat.add_mod, Nat.mul_mod, hp, hd]
    simp
  rw [h] at hn
  contradiction

theorem sourceRetained (t : Nat) : ¬Job103Phase1021Gap15Delta.Updated (R370Y58Height.j.at t) := by
  rintro (((old|one)|two)|three)
  · exact gapFree R370Y58Height.j (by decide +kernel) t (R370Y58HeightSourceHistory.after99 t).2 old
  · obtain ⟨u,eq⟩ := one.1
    exact phaseOff t ⟨1125899906841597,1125899906842624⟩
      (by decide +kernel) (by decide +kernel) u eq
  · obtain ⟨u,eq⟩ := two.1
    exact phaseOff t NexoPhase1021SignedGap6Direct.O
      (by decide +kernel) (by decide +kernel) u eq
  · obtain ⟨u,_,_,_,eq,_,_⟩ := three.1
    exact phaseOff t NexoPhase1021Gap15Direct.O
      (by decide +kernel) (by decide +kernel) u eq

end R370Y58HeightFinish


namespace R370Y58HeightJob106
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted

abbrev Prior := Job106Phase1021Gap3HeightDelta.Updated

theorem originResidue (t : Nat) : R370Y58Height.a.at t % 262144 = 261117 := by
  dsimp [R370Y58Height.a, Prog.at]
  omega

private theorem supportResidue (v : Nat) :
    NexoPhase1021Gap15Direct.O.at v % 262144 = 29693 := by
  dsimp [NexoPhase1021Gap15Direct.O, Prog.at]
  omega

private theorem supportPhase (v : Nat) :
    NexoPhase1021Gap15Direct.O.at v % 2048 = 1021 := by
  dsimp [NexoPhase1021Gap15Direct.O, Prog.at]
  omega

private theorem addedOrigin (i : Nat)
    (h : Job104Phase1021Gap15EvenDelta.Added i ∨
         Job105Phase1021Gap3ProjectionDelta.Added i ∨
         Job106Phase1021Gap3HeightDelta.Added i) :
    ∃ v, i = NexoPhase1021Gap15Direct.O.at v := by
  rcases h with h | h | h
  · obtain ⟨v, _, _, _, eq, _⟩ := h.1
    exact ⟨v, eq⟩
  · obtain ⟨v, _, _, _, _, eq, _⟩ := h.1
    exact ⟨v, eq⟩
  · obtain ⟨v, _, _, _, _, _, _, eq, _⟩ := h.1
    exact ⟨v, eq⟩

private theorem priorCases {i : Nat} (h : Prior i) :
    Job103Phase1021Gap15Delta.Updated i ∨ ∃ v, i = NexoPhase1021Gap15Direct.O.at v := by
  rcases h with (((h | h) | h) | h)
  · exact .inl h
  · exact .inr (addedOrigin i (.inl h))
  · exact .inr (addedOrigin i (.inr (.inl h)))
  · exact .inr (addedOrigin i (.inr (.inr h)))

theorem originFresh (t : Nat) : LiveNow (R370Y58Height.a.at t) ∧ ¬Prior (R370Y58Height.a.at t) := by
  have old := R370Y58HeightFinish.originFresh t
  refine ⟨old.1, ?_⟩
  intro hit
  rcases priorCases hit with hit | ⟨v, eq⟩
  · exact old.2 hit
  · have h := originResidue t
    rw [eq, supportResidue] at h
    contradiction

theorem sourceRetained (t : Nat) : ¬Prior (R370Y58Height.j.at t) := by
  intro hit
  rcases priorCases hit with hit | ⟨v, eq⟩
  · exact R370Y58HeightFinish.sourceRetained t hit
  · have h := R370Y58Height.jPhase t
    rw [eq, supportPhase] at h
    contradiction

end R370Y58HeightJob106

namespace R370Y58HeightActive
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted R370Y58Height

abbrev Prior := R370Y58232.Updated R370Y58232Active.Prior
def Cut (i : Nat) : Prop :=
  ∃ h r : Nat, 1 ≤ h ∧ Good h r ∧ i = a.at (4*r)
def Updated (i : Nat) : Prop := Prior i ∨ Cut i
def Remaining : Prop := Rest Updated

theorem row232 (w : Nat) :
    a.at w = 27*(232+243*(172397481414780773+1125899906842624*w)) := by
  dsimp only [a,Prog.at]; omega

private theorem previousCutOff (h r : Nat) (positive : 1 ≤ h) (good : Good h r) :
    ¬ R370Y58232.Cut (a.at (4*r)) := by
  rintro ⟨u,eq⟩
  have rep : r = 64*u := by
    dsimp only [a,R370Y58232.a,Prog.at] at eq
    omega
  have oldMod : center r % 4 = 2 := by
    rw [rep]
    unfold center
    omega
  obtain ⟨b,he,_⟩ := good
  cases h with
  | zero => omega
  | succ k =>
    have div : 4 ∣ center r := by
      refine ⟨4^k*b, ?_⟩
      rw [he, Nat.pow_succ]
      ac_rfl
    have H := Nat.mod_eq_zero_of_dvd div
    omega

private theorem previousRowOff (w : Nat) : ¬R370Y58.Cut (a.at w) := by
  rintro ⟨u,eq⟩
  have p : a.at w % 2187 = 1890 := by
    dsimp [a,Prog.at]; omega
  have q : R370Y58.a.at u % 2187 = 459 := by
    dsimp [R370Y58.a,Prog.at]; omega
  rw [eq,q] at p
  contradiction

theorem originFresh (h r : Nat) (positive : 1 ≤ h) (good : Good h r) :
    LiveNow (a.at (4*r)) ∧ ¬Prior (a.at (4*r)) := by
  have old := R370Y58HeightJob106.originFresh (4*r)
  refine ⟨old.1, ?_⟩
  intro hit
  change (Job106Phase1021Gap3HeightDelta.Updated (a.at (4*r)) ∨
    R370Y58.Cut (a.at (4*r))) ∨ R370Y58232.Cut (a.at (4*r)) at hit
  rcases hit with (hit | row) | zero
  · exact old.2 hit
  · exact previousRowOff (4*r) row
  · exact previousCutOff h r positive good zero

theorem sourceRetained (w : Nat) : ¬Prior (j.at w) := by
  intro hit
  change (Job106Phase1021Gap3HeightDelta.Updated (j.at w) ∨ R370Y58.Cut (j.at w)) ∨
    R370Y58232.Cut (j.at w) at hit
  rcases hit with (hit | ⟨u,eq⟩) | ⟨u,eq⟩
  · exact R370Y58HeightJob106.sourceRetained w hit
  · have H := jPhase w
    rw [eq, R370Y58.aPhase] at H
    contradiction
  · have H := jPhase w
    rw [eq, R370Y58232.aPhase] at H
    contradiction

private theorem sourceOutsideCut (w : Nat) : ¬Cut (j.at w) := by
  rintro ⟨_,r,_,_,eq⟩
  have H := jPhase w
  rw [eq,aPhase] at H
  contradiction

theorem everyHeight (h : Nat) (positive : 1 ≤ h) :
    ∃ r0, r0 < 64*4^h ∧ ∀ t, Cut (a.at (4*(r0+(64*4^h)*t))) := by
  obtain ⟨r0, bound, all⟩ := crt h
  exact ⟨r0, bound, fun t => ⟨h,_,positive,all t,rfl⟩⟩

theorem remaining_iff : R370Y58232Active.Remaining ↔ Remaining := by
  constructor
  · exact fun rem i live outside => rem i live (fun hit => outside (.inl hit))
  · intro ext i live outside
    by_cases hit : Cut i
    · obtain ⟨h,r,_,good,rfl⟩ := hit
      exact transfer h r good
        (ext _ (sourceLive (4*r))
          (fun H => H.elim (sourceRetained (4*r)) (sourceOutsideCut (4*r))))
    · exact ext i live (fun H => H.elim outside hit)

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Cut i := by
  constructor
  · rintro ⟨_, notOld, old | hit⟩
    · exact (notOld old).elim
    · exact hit
  · rintro ⟨h,r,positive,good,rfl⟩
    have H := originFresh h r positive good
    exact ⟨H.1,H.2,.inr ⟨h,r,positive,good,rfl⟩⟩

theorem witness :
    LiveNow 5445124980218338999293 ∧ ¬Prior 5445124980218338999293 ∧
      Updated 5445124980218338999293 :=
  (exact_delta _).mpr ⟨1,146,by decide,heightOne,by decide +kernel⟩

end R370Y58HeightActive
