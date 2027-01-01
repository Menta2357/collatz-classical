import Tail6
namespace Bridge30
open Mask167
open RankedUnion
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
def aux : Prog := ⟨(1024*(C 30).a+39)/243,1024*(C 30).d/243⟩
theorem books :
    meet (xp (A 30)) 60 (xp (Mask167.J 30)) 12=true ∧
    meet (yp (Mask167.J 30)) 12 (xp (Mask167.K 30)) 15=true ∧
    meet (yp (Mask167.K 30)) 15 (xp aux) 21=true ∧
    meet (yp aux) 21 Tail6.node 0=true ∧
    valid 30 (Mask167.J 30) ∧ valid 30 (Mask167.K 30) ∧ valid 30 aux := by decide +kernel
theorem entry (w : Nat) (get : Sub22.Supply 30 w) :
    Converges (Y ((Mask167.K 30).at w)) → Converges (Tail6.node.at w) := by
  obtain ⟨_,_,e3,e4,_,_,hp⟩ := books
  have a3 := shift_meet _ _ _ _ e3 w
  have a4 := shift_meet _ _ _ _ e4 w
  rw [yp_at,xp_at] at a3
  rw [yp_at] at a4
  intro y
  exact a4 (Sub22.port (by decide : 30≠9) hp get (a3 y))
theorem route (w : Nat) (get : Sub22.Supply 30 w) : Transfer ((A 30).at w) := by
  obtain ⟨e1,e2,_,_,hj,hk,_⟩ := books
  obtain ⟨_,_,_,e5,_,he⟩ := Tail6.test30
  have hn : (30:Nat)≠9 := by decide
  have a1 := shift_meet _ _ _ _ e1 w
  have a2 := shift_meet _ _ _ _ e2 w
  have a5 := shift_meet _ _ _ _ e5 w
  rw [xp_at,xp_at] at a1
  rw [yp_at,xp_at] at a2
  rw [yp_at,yp_at] at a5
  intro x
  have yj := Sub22.port hn hj get (a1 x)
  have yk := Sub22.port hn hk get (a2 yj)
  have hm := entry w get yk
  have b := shift_meet Tail6.node 0 (xp (Tail6.right 30)) 34 (by decide +kernel) w
  rw [xp_at] at b
  exact a5 (Sub22.port hn he get (b hm))
theorem priced (w : Nat) (ih : Below ((A 30).at w)) : Transfer ((A 30).at w) :=
  route w (fun i l _ _ down => ih i l down)
def Extra (i : Nat) := ∃ w, i=(A 30).at w
def UnionCut (i : Nat) := Tail6.UnionCut i ∨ Extra i
theorem disjoint {i : Nat} (hx : Extra i) : LiveNow i ∧ ¬Tail6.UnionCut i := by
  obtain ⟨w,rfl⟩ := hx
  have f := LR167.fresh (2+81*(1048576*v 30 w))
  rw [←origin] at f
  refine ⟨f.1,?_⟩
  rintro (((p|⟨r,t,h,e⟩)|⟨t,e⟩)|⟨t,e⟩)
  · exact f.2 p
  · have eq := (distinct (by decide : 30<32) h.1 e).1
    subst r
    exact (by decide : enabled 30 ≠ true) h.2.1
  · exact (by decide : (30:Nat)≠22) (distinct (by decide) (by decide) e).1
  · exact (by decide : (30:Nat)≠6) (distinct (by decide) (by decide) e).1
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest UnionCut := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl z)))))
  · intro f
    apply Tail6.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,rfl⟩ := h
      apply route w
      intro j hj out ph _
      apply f j hj
      rintro ((((old|⟨u,t,_,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)
      · exact out old
      all_goals rw [origin] at ph; unfold LR167.a at ph; omega
    · exact f i l (fun z => z.elim o h)
end Bridge30
