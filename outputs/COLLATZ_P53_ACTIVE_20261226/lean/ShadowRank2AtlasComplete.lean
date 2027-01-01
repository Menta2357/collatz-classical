import ShadowRank2AtlasNonrecursive
import ShadowRank2AtlasReturns
import CollatzResidualBase0Rank01Interface
namespace ShadowRank2AtlasComplete
open CollatzCharacterBridge.CoberturaInverted TerrasClock
open TailEvenCleanDirect (Clean BoundedClean)
open CollatzResidualBase0Rank01Interface (recursive_split entry)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem bounded (i : Nat) (rank : i%8=2) (ternary : (i+1)%3≠0) : BoundedClean (2^196) i := by
  induction i using Nat.strongRecOn with
  | ind a smaller =>
    by_cases cut : (3*a+2)%8192=0
    · rcases recursive_split ternary cut with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · intro pay hx
        have atX := (converges_shift _ 6).mpr hx
        rw [(entry (42+384*j)).1] at atX
        have prior : Transfer (42+384*j) := by
          apply smaller _ (by omega) (by omega) (by omega)
          intro k cl bound
          exact pay k cl (Nat.le_trans bound (by omega))
        rw [show 64*(42+384*j)+42=2730+24576*j by omega]
        apply ShadowRank2AtlasReturns.ret42 j _ (prior atX)
        intro k cl bound
        exact pay k cl (Nat.le_trans bound (by omega))
      · intro pay hx
        have atX := (converges_shift _ 6).mpr hx
        rw [(entry (298+384*j)).1] at atX
        have prior : Transfer (298+384*j) := by
          apply smaller _ (by omega) (by omega) (by omega)
          intro k cl bound
          exact pay k cl (Nat.le_trans bound (by omega))
        rw [show 64*(298+384*j)+42=19114+24576*j by omega]
        apply ShadowRank2AtlasReturns.ret298 j _ (prior atX)
        intro k cl bound
        exact pay k cl (Nat.le_trans bound (by omega))
    · exact ShadowRank2AtlasNonrecursive.bounded a rank ternary cut
end ShadowRank2AtlasComplete
