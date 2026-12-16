import Frozen31
import P28Block

namespace Frozen31
open CollatzCharacterBridge.CoberturaInverted
open P28Joint (origin)
open Phase13 (rank rows Allowed IH Cut Exterior)
set_option maxHeartbeats 1500000

/-- Only the original comparison is needed, including at the later source switches. -/
theorem step (k : Nat) (hk : 0 < k) (ih : IH (origin k)) :
    Converges (3^19*P28N19.d k-1) → Converges (3^31*P28N19.d k-1) := by
  obtain ⟨p19,p21,p23,p27⟩ := fourSources k hk ih
  exact P28Block.block k hk p19 p21 p23 p27

theorem ofStrictIH (k : Nat) (hk : 0 < k)
    (ih : ∀ i, Allowed i → rank i < rank (origin k) → Transfer i) :
    Converges (3^19*P28N19.d k-1) → Converges (3^31*P28N19.d k-1) :=
  step k hk (fun i ok down => ih i ok (by omega))

/-- The two results have a single restricted premise; neither consumes the other. -/
theorem simultaneous (ext : Cut) :
    (∀ a, a%2048=13 → Transfer a) ∧
    (∀ k, 0<k → Converges (3^19*P28N19.d k-1) → Converges (3^31*P28N19.d k-1)) :=
  ⟨Phase13.fromCut ext, fun k hk => step k hk (fun i hi _ => ext i hi)⟩

theorem fromExterior (ext : Exterior) :
    (∀ a, a%2048=13 → Transfer a) ∧
    (∀ k, 0<k → Converges (3^19*P28N19.d k-1) → Converges (3^31*P28N19.d k-1)) :=
  simultaneous (Phase13.restrict ext)

end Frozen31
