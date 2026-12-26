import TailEvenCleanRecurrence
namespace TailEvenClean36Uniform
open CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open TailEvenCleanDirect (BoundedClean Clean)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm
private theorem transport {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v)
    (hx : Converges x) : Converges y :=
  (pathConv right).mpr ((pathConv left).mp hx)

theorem transfer (z : Nat) (pay : ∀ i, Clean i → 2*i+1≤77371252455336267181195264*(2*(36+864*z)+1) → Transfer i) :
    Transfer (36+864*z) := by
  let j := 3*z
  have eq : 36+864*z=36+288*j := by dsimp [j];omega
  have p0 : Transfer (73+576*j) := pay _ (by unfold Clean; dsimp [j];omega) (by dsimp [j];omega)
  have p1 : Transfer (589+4608*j) := pay _ (by unfold Clean; dsimp [j];omega) (by dsimp [j];omega)
  have p2 : Transfer (4717+36864*j) := pay _ (by unfold Clean; dsimp [j];omega) (by dsimp [j];omega)
  have p3 : Transfer (50296+393216*j) := by
    rw [show 50296+393216*j=88+96*(523+12288*z) by dsimp [j];omega]
    apply TailEvenCleanDirect.transfer88_96 (523+12288*z)
    intro k ck bk
    exact pay k ck (Nat.le_trans bk (by omega))
  have p4 : Transfer (429684+3359232*j) := by
    rw [show 429684+3359232*j=84+96*(4475+104976*z) by dsimp [j];omega]
    apply TailEvenCleanDirect.transfer84_96 (4475+104976*z)
    intro k ck bk
    exact pay k ck (Nat.le_trans bk (by omega))
  have p5 : Transfer (95484+746496*j) := by
    rw [show 95484+746496*j=156+288*(331+7776*z) by dsimp [j];omega]
    apply TailEvenCleanMore.transfer156_288 (331+7776*z)
    intro k ck bk
    exact pay k ck (Nat.le_trans bk (by omega))
  have p6 : Transfer (1767+13824*j) := pay _ (by unfold Clean; dsimp [j];omega) (by dsimp [j];omega)
  have p7 : Transfer (12555+98304*j) := pay _ (by unfold Clean; dsimp [j];omega) (by dsimp [j];omega)
  have p8 : Transfer (4704+36864*j) := by
    have d96 : 96 ∣ (4704+36864*j) := ⟨49+1152*z,by dsimp [j];omega⟩
    apply TailEvenCleanRecurrence.transferDiv96 _ d96
    intro k ck bk
    unfold TailEvenCleanRecurrence.cap at bk
    exact pay k ck (Nat.le_trans bk (by dsimp [j];omega))
  have p9 : Transfer (7056+55296*j) := by
    rw [show 7056+55296*j=48+96*(73+1728*z) by dsimp [j];omega]
    apply TailEvenCleanMore.transfer48_96 (73+1728*z)
    intro k ck bk
    exact pay k ck (Nat.le_trans bk (by omega))
  have p10 : Transfer (2976+23328*j) := by
    have d96 : 96 ∣ (2976+23328*j) := ⟨31+729*z,by dsimp [j];omega⟩
    apply TailEvenCleanRecurrence.transferDiv96 _ d96
    intro k ck bk
    unfold TailEvenCleanRecurrence.cap at bk
    exact pay k ck (Nat.le_trans bk (by dsimp [j];omega))
  have p11 : Transfer (5952+46656*j) := by
    have d96 : 96 ∣ (5952+46656*j) := ⟨62+1458*z,by dsimp [j];omega⟩
    apply TailEvenCleanRecurrence.transferDiv96 _ d96
    intro k ck bk
    unfold TailEvenCleanRecurrence.cap at bk
    exact pay k ck (Nat.le_trans bk (by dsimp [j];omega))
  have p12 : Transfer (12540+98304*j) := by
    rw [show 12540+98304*j=156+288*(43+1024*z) by dsimp [j];omega]
    apply TailEvenCleanMore.transfer156_288 (43+1024*z)
    intro k ck bk
    exact pay k ck (Nat.le_trans bk (by omega))
  rw [eq]
  intro hx
  have h0 := p0 (transport (Base0Rank1Complete.r36_288L0 j) (Base0Rank1Complete.r36_288R0 j) hx)
  have h1 := p1 (transport (Base0Rank1Complete.r36_288L1 j) (Base0Rank1Complete.r36_288R1 j) h0)
  have h2 := p2 (transport (Base0Rank1Complete.r36_288L2 j) (Base0Rank1Complete.r36_288R2 j) h1)
  have h3 := p3 (transport (Base0Rank1Complete.r36_288L3 j) (Base0Rank1Complete.r36_288R3 j) h2)
  have h4 := p4 (transport (Base0Rank1Complete.r36_288L4 j) (Base0Rank1Complete.r36_288R4 j) h3)
  have h5 := p5 (transport (Base0Rank1Complete.r36_288L5 j) (Base0Rank1Complete.r36_288R5 j) h4)
  have h6 := p6 (transport (Base0Rank1Complete.r36_288L6 j) (Base0Rank1Complete.r36_288R6 j) h5)
  have h7 := p7 (transport (Base0Rank1Complete.r36_288L7 j) (Base0Rank1Complete.r36_288R7 j) h6)
  have h8 := p8 (transport (Base0Rank1Complete.r36_288L8 j) (Base0Rank1Complete.r36_288R8 j) h7)
  have h9 := p9 (transport (Base0Rank1Complete.r36_288L9 j) (Base0Rank1Complete.r36_288R9 j) h8)
  have h10 := p10 (transport (Base0Rank1Complete.r36_288L10 j) (Base0Rank1Complete.r36_288R10 j) h9)
  have h11 := p11 (transport (Base0Rank1Complete.r36_288L11 j) (Base0Rank1Complete.r36_288R11 j) h10)
  have h12 := p12 (transport (Base0Rank1Complete.r36_288L12 j) (Base0Rank1Complete.r36_288R12 j) h11)
  exact transport (Base0Rank1Complete.r36_288L13 j) (Base0Rank1Complete.r36_288R13 j) h12
theorem bounded (z : Nat) : BoundedClean 77371252455336267181195264 (36+864*z) := transfer z
#print axioms transfer
#print axioms bounded
end TailEvenClean36Uniform
