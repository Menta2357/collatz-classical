import Job106Phase1021Gap3HeightDelta
import R370Y58232Base
import R370Y58232LastCuts
import R370Y58232OriginHistory
import R370Y58232SourceHistory

namespace R370Y58232Finish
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
    exact R370Y58232.affineDisjoint p (NexoPhase1021Gap6Direct.O g) _
      H.1 (Nat.mod_self _) H.2 v w eq

theorem originFresh (t : Nat) :
    LiveNow (R370Y58232.a.at t) ∧ ¬Job103Phase1021Gap15Delta.Updated (R370Y58232.a.at t) :=
  ⟨R370Y58232.originLive t, R370Y58232.originOutsideUpdated t
    (gapFree R370Y58232.a (by decide +kernel) t (R370Y58232OriginHistory.after99 t).2)⟩

private theorem phaseOff (t : Nat) (p : Prog) (hp : p.a % 2048 = 1021)
    (hd : p.d % 2048 = 0) (u : Nat) : R370Y58232.j.at t ≠ p.at u := by
  have hn := R370Y58232.jPhase t
  intro eq
  rw [eq] at hn
  have h : p.at u % 2048 = 1021 := by
    unfold Prog.at
    rw [Nat.add_mod, Nat.mul_mod, hp, hd]
    simp
  rw [h] at hn
  contradiction

theorem sourceRetained (t : Nat) : ¬Job103Phase1021Gap15Delta.Updated (R370Y58232.j.at t) := by
  rintro (((old|one)|two)|three)
  · exact gapFree R370Y58232.j (by decide +kernel) t (R370Y58232SourceHistory.after99 t).2 old
  · obtain ⟨u,eq⟩ := one.1
    exact phaseOff t ⟨1125899906841597,1125899906842624⟩
      (by decide +kernel) (by decide +kernel) u eq
  · obtain ⟨u,eq⟩ := two.1
    exact phaseOff t NexoPhase1021SignedGap6Direct.O
      (by decide +kernel) (by decide +kernel) u eq
  · obtain ⟨u,_,_,_,eq,_,_⟩ := three.1
    exact phaseOff t NexoPhase1021Gap15Direct.O
      (by decide +kernel) (by decide +kernel) u eq

end R370Y58232Finish


namespace R370Y58232Job106
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted

abbrev Prior := Job106Phase1021Gap3HeightDelta.Updated
abbrev Remaining := R370Y58232.Exterior Prior

theorem originResidue (t : Nat) : R370Y58232.a.at t % 262144 = 261117 := by
  dsimp [R370Y58232.a, Prog.at]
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

theorem originFresh (t : Nat) : LiveNow (R370Y58232.a.at t) ∧ ¬Prior (R370Y58232.a.at t) := by
  have old := R370Y58232Finish.originFresh t
  refine ⟨old.1, ?_⟩
  intro hit
  rcases priorCases hit with hit | ⟨v, eq⟩
  · exact old.2 hit
  · have h := originResidue t
    rw [eq, supportResidue] at h
    contradiction

theorem sourceRetained (t : Nat) : ¬Prior (R370Y58232.j.at t) := by
  intro hit
  rcases priorCases hit with hit | ⟨v, eq⟩
  · exact R370Y58232Finish.sourceRetained t hit
  · have h := R370Y58232.jPhase t
    rw [eq, supportPhase] at h
    contradiction

end R370Y58232Job106
