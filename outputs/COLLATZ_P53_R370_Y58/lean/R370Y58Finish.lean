import R370Y58Job103
import R370Y58LastCuts
import R370Y58OriginHistory
import R370Y58SourceHistory

namespace R370Y58Finish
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
    exact R370Y58.affineDisjoint p (NexoPhase1021Gap6Direct.O g) _
      H.1 (Nat.mod_self _) H.2 v w eq

theorem originFresh (t : Nat) :
    LiveNow (R370Y58.a.at t) ∧ ¬R370Y58Job103.Prior (R370Y58.a.at t) :=
  ⟨R370Y58.originLive t, R370Y58.originOutsideUpdated t
    (gapFree R370Y58.a (by decide +kernel) t (R370Y58OriginHistory.after99 t).2)⟩

private theorem phaseOff (t : Nat) (p : Prog) (hp : p.a % 2048 = 1021)
    (hd : p.d % 2048 = 0) (u : Nat) : R370Y58.j.at t ≠ p.at u := by
  have hn := R370Y58.jPhase t
  intro eq
  rw [eq] at hn
  have h : p.at u % 2048 = 1021 := by
    unfold Prog.at
    rw [Nat.add_mod, Nat.mul_mod, hp, hd]
    simp
  rw [h] at hn
  contradiction

theorem sourceRetained (t : Nat) : ¬R370Y58Job103.Prior (R370Y58.j.at t) := by
  rintro (((old|one)|two)|three)
  · exact gapFree R370Y58.j (by decide +kernel) t (R370Y58SourceHistory.after99 t).2 old
  · obtain ⟨u,eq⟩ := one.1
    exact phaseOff t ⟨1125899906841597,1125899906842624⟩
      (by decide +kernel) (by decide +kernel) u eq
  · obtain ⟨u,eq⟩ := two.1
    exact phaseOff t NexoPhase1021SignedGap6Direct.O
      (by decide +kernel) (by decide +kernel) u eq
  · obtain ⟨u,_,_,_,eq,_,_⟩ := three.1
    exact phaseOff t NexoPhase1021Gap15Direct.O
      (by decide +kernel) (by decide +kernel) u eq

theorem remaining_iff :
    Job103Phase1021Gap15Delta.RemainingCandidateLocal ↔ R370Y58Job103.Remaining :=
  R370Y58Job103.remaining_iff R370Y58.sourceLive sourceRetained

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬R370Y58Job103.Prior i ∧ R370Y58.Updated R370Y58Job103.Prior i) ↔
      R370Y58.Cut i :=
  R370Y58Job103.exact_delta originFresh i

theorem witness :
    LiveNow 41589053708906265597 ∧
    ¬ R370Y58Job103.Prior 41589053708906265597 ∧
    R370Y58.Updated R370Y58Job103.Prior 41589053708906265597 :=
  (exact_delta _).mpr ⟨0, rfl⟩

end R370Y58Finish
