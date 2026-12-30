import R370RemProjectionCore

namespace R370RemProjection
open Pruned370 Selector370Data Selector370Good
open NexoRootMinimumCombined NexoReserveMinimalOneArm NexoRootMinimumPartition
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def rootTree : Tree := (.fork (.fork Pruned370Piece00.cert (.fork Pruned370Piece01.cert (.fork (.fork (.fork (.fork Pruned370Piece02.cert (.fork Pruned370Piece03.cert (.fork Pruned370Piece04.cert Pruned370Piece05.cert))) Pruned370Piece06.cert) (.fork (.fork (.fork (.fork (.fork Pruned370Piece07.cert Pruned370Piece08.cert) Pruned370Piece09.cert) Pruned370Piece10.cert) Pruned370Piece11.cert) Pruned370Piece12.cert)) (.fork Pruned370Piece13.cert (.fork Pruned370Piece14.cert (.fork (.fork (.fork Pruned370Piece15.cert Pruned370Piece16.cert) Pruned370Piece17.cert) Pruned370Piece18.cert)))))) (.fork (.fork (.fork (.fork Pruned370Piece19.cert (.fork (.fork Pruned370Piece20.cert (.fork (.fork (.fork Pruned370Piece21.cert Pruned370Piece22.cert) Pruned370Piece23.cert) Pruned370Piece24.cert)) Pruned370Piece25.cert)) (.fork (.fork Pruned370Piece26.cert (.fork Pruned370Piece27.cert Pruned370Piece28.cert)) (.fork (.fork Pruned370Piece29.cert (.fork Pruned370Piece30.cert Pruned370Piece31.cert)) (.fork (.fork Pruned370Piece32.cert Pruned370Piece33.cert) Pruned370Piece34.cert)))) Pruned370Piece35.cert) (.fork (.fork (.fork Pruned370Piece36.cert (.fork Pruned370Piece37.cert (.fork (.fork Pruned370Piece38.cert Pruned370Piece39.cert) Pruned370Piece40.cert))) (.fork Pruned370Piece41.cert (.fork (.fork Pruned370Piece42.cert Pruned370Piece43.cert) (.fork (.fork Pruned370Piece44.cert Pruned370Piece45.cert) Pruned370Piece46.cert)))) (.fork (.fork (.fork Pruned370Piece47.cert Pruned370Piece48.cert) (.fork Pruned370Piece49.cert (.fork Pruned370Piece50.cert (.fork Pruned370Piece51.cert Pruned370Piece52.cert)))) (.fork (.fork Pruned370Piece53.cert (.fork Pruned370Piece54.cert Pruned370Piece55.cert)) (.fork Pruned370Piece56.cert (.fork Pruned370Piece57.cert (.fork Pruned370Piece58.cert (.fork Pruned370Piece59.cert Pruned370Piece60.cert)))))))))

theorem matchOK : aligned partition rootTree = true := by decide +kernel

def selectedBank : List Prog := seeds partition rootTree

theorem selectedRem {bank s} (h : Selected bank s) : Rem root s := by
  obtain ⟨p,mem,v,im⟩ := h
  clear mem
  induction im with
  | rest found => exact ⟨_,_,found,rfl⟩
  | lower _ _ _ ih => exact ih

theorem classicalClosure
    (rootTreeOK : treeOK 3 4 rootTree = true)
    (rootCovers : covers root rootTree = true)
    (pay : ∀ s, Selected selectedBank s → Transfer (27*s)) :
    ∀ n, 0<n → CollatzCharacterBridge.CoberturaInverted.Converges n := by
  apply NexoRootMinimumCombined.classicalClosure
  intro n _ bad
  have H := NexoR370BoundedWitness.min_phase n bad
  have eq : n=3+4*(n/4) := by omega
  exact exclude 3 4 partition rootTree matchOK checked rootTreeOK rootCovers pay (n/4)
    (by rwa [←eq])

end R370RemProjection
