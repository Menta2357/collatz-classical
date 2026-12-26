import K16ExpandedSymm
namespace K16TripleSymm
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem triple (m : Nat) (odd : m%2=1)
    (g1 : K16ExpandedSymm.OuterGuard (9*m))
    (g2 : K16ExpandedSymm.OuterGuard ((9*m+1)/2))
    (g3 : K16ExpandedSymm.OuterGuard ((3*m+1)/2)) :
    Converges (27*m-1) → Converges m := by
  have H1 := K16ExpandedSymm.outerRule (9*m) g1
  have H2 := K16ExpandedSymm.outerRule ((9*m+1)/2) g2
  have H3 := K16ExpandedSymm.outerRule ((3*m+1)/2) g3
  rw [show 3*(9*m)-1=27*m-1 by omega] at H1
  have f1 := shift_meet ⟨9,18⟩ 1 ⟨14,27⟩ 0 (by decide +kernel) (m/2)
  have f2 := shift_meet ⟨5,9⟩ 0 ⟨3,6⟩ 1 (by decide +kernel) (m/2)
  have f3 := shift_meet ⟨3,6⟩ 1 ⟨5,9⟩ 0 (by decide +kernel) (m/2)
  have f4 := shift_meet ⟨2,3⟩ 0 ⟨1,2⟩ 1 (by decide +kernel) (m/2)
  dsimp [Prog.at] at f1 f2 f3 f4
  rw [show 9+18*(m/2)=9*m by omega,show 14+27*(m/2)=3*((9*m+1)/2)-1 by omega] at f1
  rw [show 5+9*(m/2)=(9*m+1)/2 by omega,show 3+6*(m/2)=3*m by omega] at f2 f3
  rw [show (9*m+1)/2=3*((3*m+1)/2)-1 by omega] at f3
  rw [show 2+3*(m/2)=(3*m+1)/2 by omega,show 1+2*(m/2)=m by omega] at f4
  exact fun a => f4 (H3 (f3 (f2 (H2 (f1 (H1 a))))))
#print axioms triple
end K16TripleSymm
