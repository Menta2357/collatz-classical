import ShadowOrientedForwardOneGet

namespace ShadowOriented471DyadicGetV2
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open JointGate92V7Last22Guard (AvoidGate)
open Rest28Triple (Get)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def root : Prog := ⟨188887,524288⟩
def leaf : Prog := ⟨19921,55296⟩

theorem leafChecks :
    Q19Exact.checkLeaf leaf ∧ Q19Exact.separate leaf ∧
    Q19Exact.neq leaf 167 ∧ Q19Exact.neq leaf 1021 ∧ AvoidGate leaf.a leaf.d := by
  decide +kernel

theorem price (t : Nat) : NewDown (root.at t) (leaf.at t) :=
  AutoRank.sound weights522 ⟨root.a,root.d,leaf.a,leaf.d⟩ (by decide +kernel) t

theorem transfer (t : Nat) (get : Get (root.at t)) : Transfer (root.at t) := by
  obtain ⟨ok,sep,off167,off1021,gate⟩ := leafChecks
  have lower := Q19Exact.payExact (p:=leaf) (w:=t) ok sep (price t)
    ⟨Q19Exact.notPhase t off167,Q19Exact.notPhase t off1021⟩ gate get
  have left := shift_meet (xp root) 9 (xp leaf) 1 (by decide +kernel) t
  have right := shift_meet (yp leaf) 7 (yp root) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at left
  rw [yp_at,yp_at] at right
  exact fun h => right (lower (left h))
theorem supported (a : Nat) (h : a%524288=188887) (get : Get a) : Transfer a := by
  have E : a=root.at (a/524288) := by change a=188887+524288*(a/524288); omega
  rw [E] at get ⊢
  exact transfer _ get

theorem includesOriginal (t : Nat) :
    (ShadowOrientedForwardOneGet.root.at t)%524288=188887 := by
  change (1237946393047+2507653251072*t)%524288=188887
  omega
end ShadowOriented471DyadicGetV2
