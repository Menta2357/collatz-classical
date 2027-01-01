import NexoR370ProjectedSevenLocal
namespace NexoTernaryMidHeightAdmission
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
structure Row where
  r : Nat
  u : Nat
def O (p : Row) : Prog := ⟨(3^(p.r+1)*p.u-3)/4,54*3^(p.r+1)⟩
def K (p : Row) : Prog := ⟨2^p.r*p.u-1,216*2^p.r⟩
def Allowed (p : Row) : Prop :=
  7≤p.r ∧ p.r≤12 ∧ 0<p.u ∧ p.u<216 ∧ p.u%2=1 ∧ p.u%3≠0 ∧
  (3^(p.r+1)*p.u-3)%8=4 ∧ (2^p.r*p.u-1)%54≠9
instance (p : Row) : Decidable (Allowed p) := by unfold Allowed; infer_instance
def rows : List Row := [⟨7,7⟩,⟨7,23⟩,⟨7,31⟩,⟨7,47⟩,⟨7,55⟩,⟨7,71⟩,⟨7,79⟩,⟨7,103⟩,⟨7,119⟩,⟨7,127⟩,⟨7,143⟩,⟨7,151⟩,⟨7,167⟩,⟨7,175⟩,⟨7,191⟩,⟨7,199⟩,⟨7,215⟩,⟨8,5⟩,⟨8,13⟩,⟨8,29⟩,⟨8,37⟩,⟨8,53⟩,⟨8,77⟩,⟨8,85⟩,⟨8,101⟩,⟨8,109⟩,⟨8,125⟩,⟨8,133⟩,⟨8,149⟩,⟨8,157⟩,⟨8,173⟩,⟨8,181⟩,⟨8,197⟩,⟨8,205⟩,⟨9,7⟩,⟨9,23⟩,⟨9,31⟩,⟨9,47⟩,⟨9,55⟩,⟨9,79⟩,⟨9,95⟩,⟨9,103⟩,⟨9,119⟩,⟨9,127⟩,⟨9,143⟩,⟨9,151⟩,⟨9,167⟩,⟨9,175⟩,⟨9,191⟩,⟨9,199⟩,⟨9,215⟩,⟨10,5⟩,⟨10,13⟩,⟨10,29⟩,⟨10,37⟩,⟨10,53⟩,⟨10,61⟩,⟨10,77⟩,⟨10,85⟩,⟨10,101⟩,⟨10,109⟩,⟨10,125⟩,⟨10,133⟩,⟨10,149⟩,⟨10,173⟩,⟨10,181⟩,⟨10,197⟩,⟨10,205⟩,⟨11,7⟩,⟨11,23⟩,⟨11,31⟩,⟨11,47⟩,⟨11,55⟩,⟨11,71⟩,⟨11,79⟩,⟨11,95⟩,⟨11,103⟩,⟨11,127⟩,⟨11,143⟩,⟨11,151⟩,⟨11,167⟩,⟨11,175⟩,⟨11,191⟩,⟨11,199⟩,⟨11,215⟩,⟨12,5⟩,⟨12,13⟩,⟨12,29⟩,⟨12,37⟩,⟨12,53⟩,⟨12,61⟩,⟨12,77⟩,⟨12,85⟩,⟨12,101⟩,⟨12,109⟩,⟨12,125⟩,⟨12,133⟩,⟨12,149⟩,⟨12,157⟩,⟨12,173⟩,⟨12,197⟩,⟨12,205⟩]
theorem allOK : rows.all (fun p => decide (Allowed p ∧ NexoR370ProjectedSevenLocal.LeafOK (O p) (K p)))=true := by decide +kernel
theorem pay (p : Row) (mem : p∈rows) (v : Nat)
    (get : ∀ j, LiveNow j → ¬Rest28Triple.Candidate j → newRank j < newRank ((O p).at v) → Transfer j) : Transfer ((K p).at v) := by
  have H := of_decide_eq_true (List.all_eq_true.mp allOK p mem)
  exact NexoR370ProjectedSevenLocal.leaf (O p) (K p) v H.2 get
#print axioms allOK
#print axioms pay
end NexoTernaryMidHeightAdmission
