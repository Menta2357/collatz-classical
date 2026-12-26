import PortV7J2Repair38
import CollatzResidualBase0Rank0P53Level42
namespace PortV7J2NetDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open GapSeven205Compose (masks)
abbrev target := PortV7HeldOutJ2.target
def Active (i : Nat) : Prop := Blind2.Removed i ∨ Adapt2065.Level42 i
def accepted (t : Nat) : Prop := (∃ r m v, (r,m) ∈ PortV7HeldOutJ2.boxes ∧ t=r+m*v) ∨ ∃ v, t=38+256*v
def Candidate (i : Nat) : Prop := ∃ t, accepted t ∧ i=target t
def Cut (i : Nat) : Prop := Active i ∨ Candidate i

theorem alive (t : Nat) : LiveNow (target t) := by
  unfold target PortV7HeldOutJ2.target
  exact (PortNightLive.alive _ _ t (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (Or.inr (by omega)) (by omega)).1

theorem fresh (t : Nat) : ¬Active (target t) := by
  rintro (prior|⟨k,eq⟩)
  · exact PortV7ExteriorGuard.notRemoved 4098131463859197 45598946227126272 t
      (by unfold PortV7ExteriorGuard.Avoids; decide +kernel) prior
  · have E := congrArg (fun x : Nat => x%2048) eq
    change (4098131463859197+45598946227126272*t)%2048 = (2065+2040062320599686732316672*k)%2048 at E
    omega

theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Active i ∧ Cut i) ↔ Candidate i := by
  constructor
  · rintro ⟨_,out,disj⟩
    exact disj.resolve_left out
  · rintro ⟨t,h,rfl⟩
    exact ⟨alive t,fresh t,.inr ⟨t,h,rfl⟩⟩

theorem transferFamily (ext : PortV7HeldOutJ2.Exterior) (i : Nat) (h : Candidate i) : Transfer i := by
  obtain ⟨t,choice,rfl⟩ := h
  rcases choice with ⟨r,m,v,hm,rfl⟩ | ⟨v,rfl⟩
  · exact PortV7HeldOutJ2.solves r m v hm ext
  · exact PortV7J2Repair38.solvesClass ext v
end PortV7J2NetDelta

