import Net11

namespace Net11Disjoint
set_option maxHeartbeats 150000000

/-- The eleven new arithmetic progressions do not meet any of the fifteen
    previous progressions, including those sharing a residue modulo 2048. -/
theorem no_old_port (p : Net11.Port) (q : Net15.Port) (t u : Nat) :
    Net11.target p t ≠ Net15.target q u := by
  cases p <;> cases q <;> dsimp [Net11.target, Net15.target] <;> omega

theorem fresh_from_old (i : Nat) (h : Net11.PortCut i) : ¬Net15.PortCut i := by
  rcases h with ⟨⟨p,t⟩,hp⟩
  rintro ⟨⟨q,u⟩,hq⟩
  exact no_old_port p q t u (hp.symm.trans hq)

#print axioms no_old_port
#print axioms fresh_from_old
end Net11Disjoint
