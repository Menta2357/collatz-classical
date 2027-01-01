import Sub22
namespace Tail6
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
def left (r : Nat) : Prog := ⟨(256*(C r).a+57)/27,256*(C r).d/27⟩
def right (r : Nat) : Prog := ⟨(8388608*(C r).a+1039011)/531441,8388608*(C r).d/531441⟩
theorem books :
    meet (yp (K 6)) 15 (xp (left 6)) 19=true ∧
    meet (yp (left 6)) 19 (xp (right 6)) 34=true ∧
    meet (yp (right 6)) 23 (yp (A 6)) 49=true ∧
    valid 6 (left 6) ∧ valid 6 (right 6) := by decide +kernel
theorem route (w : Nat) (get : Sub22.Supply 6 w) : Transfer ((A 6).at w) := by
  obtain ⟨e1,e2,e3,_,_,hb,hf,hk⟩ := Sub22.books (r:=6) (.inr rfl)
  obtain ⟨e4,e5,e6,hd,he⟩ := books
  have hn : (6:Nat)≠9 := by decide
  have a1 := shift_meet _ _ _ _ e1 w
  have a2 := shift_meet _ _ _ _ e2 w
  have a3 := shift_meet _ _ _ _ e3 w
  have a4 := shift_meet _ _ _ _ e4 w
  have a5 := shift_meet _ _ _ _ e5 w
  have a6 := shift_meet _ _ _ _ e6 w
  rw [xp_at,xp_at] at a1
  rw [yp_at,xp_at] at a2 a3 a4 a5
  rw [yp_at,yp_at] at a6
  intro x
  have yb := Sub22.port hn hb get (a1 x)
  have yf := Sub22.port hn hf get (a2 yb)
  have yk := Sub22.port hn hk get (a3 yf)
  have yd := Sub22.port hn hd get (a4 yk)
  exact a6 (Sub22.port hn he get (a5 yd))
theorem priced (w : Nat) (ih : Below ((A 6).at w)) : Transfer ((A 6).at w) :=
  route w (fun i l _ _ down => ih i l down)
def Extra (i : Nat) := ∃ w, i=(A 6).at w
def UnionCut (i : Nat) := Sub22.UnionCut i ∨ Extra i
theorem disjoint {i : Nat} (hx : Extra i) : LiveNow i ∧ ¬Sub22.UnionCut i := by
  obtain ⟨w,rfl⟩ := hx
  have f := LR167.fresh (2+81*(1048576*v 6 w))
  rw [←origin] at f
  refine ⟨f.1,?_⟩
  rintro ((p|⟨r,t,h,e⟩)|⟨t,e⟩)
  · exact f.2 p
  · have eq := (distinct (by decide : 6<32) h.1 e).1
    subst r
    exact (by decide : enabled 6 ≠ true) h.2.1
  · exact (by decide : (6:Nat)≠22) (distinct (by decide) (by decide) e).1
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest UnionCut := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl z))))
  · intro f
    apply Sub22.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,rfl⟩ := h
      apply route w
      intro j hj out ph _
      apply f j hj
      rintro (((old|⟨u,t,_,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)
      · exact out old
      all_goals rw [origin] at ph; unfold LR167.a at ph; omega
    · exact f i l (fun z => z.elim o h)
def node : Prog := ⟨2019613894585967740616171,2153693963075557766310747⟩
def apart : Prog := ⟨18176525051273709665545538,19383245667680019896796723⟩
theorem test30 :
    meet (yp (K 30)) 15 (xp (left 30)) 19=true ∧
    meet (yp (left 30)) 19 apart 0=true ∧
    meet (xp (right 30)) 34 node 0=true ∧
    meet (yp (right 30)) 23 (yp (A 30)) 49=true ∧
    valid 30 (left 30) ∧ valid 30 (right 30) := by decide +kernel
theorem stop30 (w : Nat) :
    TerrasClock.orbit ((yp (left 30)).at w) 19 ≠ TerrasClock.orbit ((xp (right 30)).at w) 34 := by
  obtain ⟨_,l,r,_⟩ := test30
  rw [meet_sound _ _ _ _ l w, meet_sound _ _ _ _ r w]
  change apart.at w ≠ node.at w
  simp only [Prog.at, apart, node]
  omega
end Tail6
