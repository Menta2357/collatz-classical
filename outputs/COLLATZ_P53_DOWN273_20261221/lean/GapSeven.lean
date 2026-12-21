import Every85Net
namespace GapSeven
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
theorem left (u : Nat) : Path (48+64*u) 5 (5+6*u) 1 16 "EEEEO" := by
  have b : Path 48 5 5 1 16 "EEEEO" := by unfold Path; decide +kernel
  exact liftAffine (z:=2) b (by decide) (by decide) u
theorem right (u : Nat) : Path (55+64*u) 5 (47+54*u) 3 19 "OOOEE" := by
  have b : Path 55 5 47 3 19 "OOOEE" := by unfold Path; decide +kernel
  exact liftAffine (z:=2) b (by decide) (by decide) u
theorem guards85 :
    P53Flex.AffineFlex 39521347142025 108452942008704 ∧ Phase1107DoubleWide.MaskOK 39521347142025 108452942008704=true := by
  constructor
  · unfold P53Flex.AffineFlex; decide +kernel
  · decide +kernel
theorem price85 (u : Nat) : P53Balance.NewDown (90749427319380639829+249031044995078946816*u) (39521347142025+108452942008704*u) :=
  AutoRank.sound P53Balance.weights522 ⟨90749427319380639829,249031044995078946816,39521347142025,108452942008704⟩ (by decide +kernel) u
theorem guards1107 :
    P53Flex.AffineFlex 3337428744662025 8784688302705024 ∧ Phase1107DoubleWide.MaskOK 3337428744662025 8784688302705024=true := by
  constructor
  · unfold P53Flex.AffineFlex; decide +kernel
  · decide +kernel
theorem price1107 (u : Nat) : P53Balance.NewDown (1033398476236549806146643+2720083094132915643088896*u) (3337428744662025+8784688302705024*u) :=
  AutoRank.sound P53Balance.weights522 ⟨1033398476236549806146643,2720083094132915643088896,3337428744662025,8784688302705024⟩ (by decide +kernel) u
#print axioms left
#print axioms right
end GapSeven
