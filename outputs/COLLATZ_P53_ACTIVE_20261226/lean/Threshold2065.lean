import SixGate
namespace Threshold2065
open RankedUnion
open SixGate (Base guardedSource sep OldPhase)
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

theorem liveA (t : Nat) : LiveNow (2065+8160249282398746929266688*t) ∧ ¬Base (2065+8160249282398746929266688*t) := by
  apply guardedSource 2065 8160249282398746929266688 17 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2065+8160249282398746929266688*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2065+8160249282398746929266688*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem liveJ (t : Nat) : LiveNow (249+994832638743300110548992*t) ∧ ¬Base (249+994832638743300110548992*t) := by
  apply guardedSource 249 994832638743300110548992 249 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 249+994832638743300110548992*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 249+994832638743300110548992*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega


def a (s : Nat) := 2065+8160249282398746929266688*s
def j (s : Nat) := 249+994832638743300110548992*s

theorem support (s : Nat) : a s = 2065 + 463856467968 * (2^44 * s) ∧
    j s = 249 + 2^29 * 3^32 * s := by
  unfold a j
  simp only [← Nat.mul_assoc]
  constructor <;> trivial

theorem price (s : Nat) : NewDown (a s) (j s) :=
  AutoRank.sound weights522 ⟨2065,8160249282398746929266688,249,994832638743300110548992⟩ (by decide +kernel) s

theorem rule (s : Nat) (ih : Lower Base (a s)) : Transfer (a s) := by
  have p := ih (j s) (liveJ s).1 (liveJ s).2 (price s)
  have x := shift_meet (xp ⟨2065,8160249282398746929266688⟩) 75 (xp ⟨249,994832638743300110548992⟩) 26 (by decide +kernel) s
  have y := shift_meet (yp ⟨249,994832638743300110548992⟩) 29 (yp ⟨2065,8160249282398746929266688⟩) 78 (by decide +kernel) s
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  exact fun hx => y (p (x hx))

theorem solved : Solves Base (fun i => ∃ s, i = a s) := by
  rintro i ⟨s,rfl⟩ _ _
  exact rule s

#print axioms solved
end Threshold2065
