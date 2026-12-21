import Phase829Row308

namespace Phase829Incoming
open R107Adaptive (rows523)
open Phase829Books

private def permitted (e : Four.Row) : Bool :=
  decide ((e.a=39 ∧ e.d=2048 ∧ e.b=2877 ∧ e.s=147456) ∨
    e.b%Nat.gcd e.s 2048 ≠ 829%Nat.gcd e.s 2048)

theorem checked523 : rows523.all permitted = true := by decide +kernel

/-- The only rank edge entering 829 is row 308, from phase 39. -/
theorem unique523 {j i : Nat} (h : AutoRank.Edge rows523 j i)
    (target : j%2048=829) :
    ∃ u : Nat, i=Phase829Row308.emitter u ∧ j=row308_a u := by
  obtain ⟨e,he,t,rfl,rfl⟩ := h
  have v := List.all_eq_true.mp checked523 e he
  simp only [permitted,decide_eq_true_eq] at v
  rcases v with ⟨ha,hd,hb,hs⟩ | avoid
  · refine ⟨t,?_,?_⟩
    · simp only [Phase829Row308.emitter,ha,hd]
    · simp only [row308_a,hb,hs]
  · exact False.elim (Four.affineAvoid avoid target)

end Phase829Incoming
