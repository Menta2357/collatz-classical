import SixGate
namespace RankGate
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

inductive Family where
  | p0 | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8

def origin : Family → Nat → Nat
  | .p0, t => 2251+463856467968*t
  | .p1, t => 2347+463856467968*t
  | .p2, t => 2367+463856467968*t
  | .p3, t => 2517+463856467968*t
  | .p4, t => 2521+463856467968*t
  | .p5, t => 2571+463856467968*t
  | .p6, t => 2395+463856467968*t
  | .p7, t => 2557+463856467968*t
  | .p8, t => 2433+463856467968*t

def Part (p : Family) (i : Nat) := ∃ t, i=origin p t
def Cut (i : Nat) := ∃ p, Part p i
def Removed (i : Nat) := Base i ∨ Cut i


theorem safe0 (t : Nat) : LiveNow (2251+463856467968*t) ∧ ¬Base (2251+463856467968*t) := by
  apply guardedSource 2251 463856467968 203 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2251+463856467968*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2251+463856467968*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe1 (t : Nat) : LiveNow (373+51539607552*t) ∧ ¬Base (373+51539607552*t) := by
  apply guardedSource 373 51539607552 373 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 373+51539607552*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 373+51539607552*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe2 (t : Nat) : LiveNow (373+77309411328*t) ∧ ¬Base (373+77309411328*t) := by
  apply guardedSource 373 77309411328 373 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 373+77309411328*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 373+77309411328*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe3 (t : Nat) : LiveNow (151+32614907904*t) ∧ ¬Base (151+32614907904*t) := by
  apply guardedSource 151 32614907904 151 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 151+32614907904*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 151+32614907904*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe4 (t : Nat) : LiveNow (261+57982058496*t) ∧ ¬Base (261+57982058496*t) := by
  apply guardedSource 261 57982058496 261 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 261+57982058496*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 261+57982058496*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe5 (t : Nat) : LiveNow (2347+463856467968*t) ∧ ¬Base (2347+463856467968*t) := by
  apply guardedSource 2347 463856467968 299 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2347+463856467968*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2347+463856467968*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe6 (t : Nat) : LiveNow (247+48922361856*t) ∧ ¬Base (247+48922361856*t) := by
  apply guardedSource 247 48922361856 247 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 247+48922361856*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 247+48922361856*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe7 (t : Nat) : LiveNow (135+27518828544*t) ∧ ¬Base (135+27518828544*t) := by
  apply guardedSource 135 27518828544 135 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 135+27518828544*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 135+27518828544*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe8 (t : Nat) : LiveNow (2367+463856467968*t) ∧ ¬Base (2367+463856467968*t) := by
  apply guardedSource 2367 463856467968 319 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2367+463856467968*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2367+463856467968*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe9 (t : Nat) : LiveNow (235+46438023168*t) ∧ ¬Base (235+46438023168*t) := by
  apply guardedSource 235 46438023168 235 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 235+46438023168*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 235+46438023168*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe10 (t : Nat) : LiveNow (397+78364164096*t) ∧ ¬Base (397+78364164096*t) := by
  apply guardedSource 397 78364164096 397 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 397+78364164096*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 397+78364164096*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe11 (t : Nat) : LiveNow (249+48922361856*t) ∧ ¬Base (249+48922361856*t) := by
  apply guardedSource 249 48922361856 249 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 249+48922361856*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 249+48922361856*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe12 (t : Nat) : LiveNow (2517+463856467968*t) ∧ ¬Base (2517+463856467968*t) := by
  apply guardedSource 2517 463856467968 469 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2517+463856467968*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2517+463856467968*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe13 (t : Nat) : LiveNow (235+43486543872*t) ∧ ¬Base (235+43486543872*t) := by
  apply guardedSource 235 43486543872 235 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 235+43486543872*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 235+43486543872*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe14 (t : Nat) : LiveNow (223+41278242816*t) ∧ ¬Base (223+41278242816*t) := by
  apply guardedSource 223 41278242816 223 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 223+41278242816*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 223+41278242816*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe15 (t : Nat) : LiveNow (2521+463856467968*t) ∧ ¬Base (2521+463856467968*t) := by
  apply guardedSource 2521 463856467968 473 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2521+463856467968*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2521+463856467968*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe16 (t : Nat) : LiveNow (373+57982058496*t) ∧ ¬Base (373+57982058496*t) := by
  apply guardedSource 373 57982058496 373 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 373+57982058496*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 373+57982058496*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe17 (t : Nat) : LiveNow (427+77309411328*t) ∧ ¬Base (427+77309411328*t) := by
  apply guardedSource 427 77309411328 427 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 427+77309411328*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 427+77309411328*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe18 (t : Nat) : LiveNow (2571+463856467968*t) ∧ ¬Base (2571+463856467968*t) := by
  apply guardedSource 2571 463856467968 523 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2571+463856467968*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2571+463856467968*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe19 (t : Nat) : LiveNow (219+38654705664*t) ∧ ¬Base (219+38654705664*t) := by
  apply guardedSource 219 38654705664 219 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 219+38654705664*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 219+38654705664*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe20 (t : Nat) : LiveNow (457+82556485632*t) ∧ ¬Base (457+82556485632*t) := by
  apply guardedSource 457 82556485632 457 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 457+82556485632*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 457+82556485632*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe21 (t : Nat) : LiveNow (2395+463856467968*t) ∧ ¬Base (2395+463856467968*t) := by
  apply guardedSource 2395 463856467968 347 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2395+463856467968*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2395+463856467968*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe22 (t : Nat) : LiveNow (373+154618822656*t) ∧ ¬Base (373+154618822656*t) := by
  apply guardedSource 373 154618822656 373 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 373+154618822656*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 373+154618822656*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe23 (t : Nat) : LiveNow (75+29386561536*t) ∧ ¬Base (75+29386561536*t) := by
  apply guardedSource 75 29386561536 75 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 75+29386561536*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 75+29386561536*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe24 (t : Nat) : LiveNow (223+86973087744*t) ∧ ¬Base (223+86973087744*t) := by
  apply guardedSource 223 86973087744 223 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 223+86973087744*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 223+86973087744*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe25 (t : Nat) : LiveNow (151+58773123072*t) ∧ ¬Base (151+58773123072*t) := by
  apply guardedSource 151 58773123072 151 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 151+58773123072*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 151+58773123072*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe26 (t : Nat) : LiveNow (25769804149+51539607552*t) ∧ ¬Base (25769804149+51539607552*t) := by
  apply guardedSource 25769804149 51539607552 373 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 25769804149+51539607552*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 25769804149+51539607552*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe27 (t : Nat) : LiveNow (51539607925+103079215104*t) ∧ ¬Base (51539607925+103079215104*t) := by
  apply guardedSource 51539607925 103079215104 373 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 51539607925+103079215104*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 51539607925+103079215104*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe28 (t : Nat) : LiveNow (77309411701+154618822656*t) ∧ ¬Base (77309411701+154618822656*t) := by
  apply guardedSource 77309411701 154618822656 373 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 77309411701+154618822656*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 77309411701+154618822656*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe29 (t : Nat) : LiveNow (14693280843+29386561536*t) ∧ ¬Base (14693280843+29386561536*t) := by
  apply guardedSource 14693280843 29386561536 1099 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 14693280843+29386561536*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 14693280843+29386561536*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe30 (t : Nat) : LiveNow (43486544095+86973087744*t) ∧ ¬Base (43486544095+86973087744*t) := by
  apply guardedSource 43486544095 86973087744 223 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 43486544095+86973087744*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 43486544095+86973087744*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe31 (t : Nat) : LiveNow (29386561687+58773123072*t) ∧ ¬Base (29386561687+58773123072*t) := by
  apply guardedSource 29386561687 58773123072 151 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 29386561687+58773123072*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 29386561687+58773123072*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe32 (t : Nat) : LiveNow (2557+463856467968*t) ∧ ¬Base (2557+463856467968*t) := by
  apply guardedSource 2557 463856467968 509 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2557+463856467968*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2557+463856467968*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe33 (t : Nat) : LiveNow (151+55037657088*t) ∧ ¬Base (151+55037657088*t) := by
  apply guardedSource 151 55037657088 151 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 151+55037657088*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 151+55037657088*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe34 (t : Nat) : LiveNow (261+97844723712*t) ∧ ¬Base (261+97844723712*t) := by
  apply guardedSource 261 97844723712 261 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 261+97844723712*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 261+97844723712*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe35 (t : Nat) : LiveNow (27518828695+55037657088*t) ∧ ¬Base (27518828695+55037657088*t) := by
  apply guardedSource 27518828695 55037657088 151 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 27518828695+55037657088*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 27518828695+55037657088*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe36 (t : Nat) : LiveNow (2433+463856467968*t) ∧ ¬Base (2433+463856467968*t) := by
  apply guardedSource 2433 463856467968 385 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2433+463856467968*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2433+463856467968*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe37 (t : Nat) : LiveNow (151+115964116992*t) ∧ ¬Base (151+115964116992*t) := by
  apply guardedSource 151 115964116992 151 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 151+115964116992*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 151+115964116992*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe38 (t : Nat) : LiveNow (121+92876046336*t) ∧ ¬Base (121+92876046336*t) := by
  apply guardedSource 121 92876046336 121 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 121+92876046336*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 121+92876046336*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe39 (t : Nat) : LiveNow (57982058647+115964116992*t) ∧ ¬Base (57982058647+115964116992*t) := by
  apply guardedSource 57982058647 115964116992 151 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 57982058647+115964116992*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 57982058647+115964116992*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe40 (t : Nat) : LiveNow (17414258733+34828517376*t) ∧ ¬Base (17414258733+34828517376*t) := by
  apply guardedSource 17414258733 34828517376 45 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 17414258733+34828517376*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 17414258733+34828517376*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe41 (t : Nat) (dr : ¬ Base0Direct27.Direct (44079842419+88159684608*t)) : LiveNow (44079842419+88159684608*t) ∧ ¬Base (44079842419+88159684608*t) := by
  apply guardedSource 44079842419 88159684608 1139 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · exact dr
  · generalize eq : 44079842419+88159684608*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe42 (t : Nat) : LiveNow (146767085949+293534171136*t) ∧ ¬Base (146767085949+293534171136*t) := by
  apply guardedSource 146767085949 293534171136 381 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 146767085949+293534171136*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 146767085949+293534171136*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe43 (t : Nat) : LiveNow (28991029399+231928233984*t) ∧ ¬Base (28991029399+231928233984*t) := by
  apply guardedSource 28991029399 231928233984 151 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 28991029399+231928233984*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 28991029399+231928233984*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe44 (t : Nat) : LiveNow (23219011705+185752092672*t) ∧ ¬Base (23219011705+185752092672*t) := by
  apply guardedSource 23219011705 185752092672 121 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 23219011705+185752092672*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 23219011705+185752092672*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe45 (t : Nat) : LiveNow (144955146391+231928233984*t) ∧ ¬Base (144955146391+231928233984*t) := by
  apply guardedSource 144955146391 231928233984 151 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 144955146391+231928233984*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 144955146391+231928233984*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe46 (t : Nat) : LiveNow (366917714301+587068342272*t) ∧ ¬Base (366917714301+587068342272*t) := by
  apply guardedSource 366917714301 587068342272 381 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 366917714301+587068342272*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 366917714301+587068342272*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe47 (t : Nat) : LiveNow (173946175861+463856467968*t) ∧ ¬Base (173946175861+463856467968*t) := by
  apply guardedSource 173946175861 463856467968 373 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 173946175861+463856467968*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 173946175861+463856467968*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe48 (t : Nat) : LiveNow (97844723895+260919263232*t) ∧ ¬Base (97844723895+260919263232*t) := by
  apply guardedSource 97844723895 260919263232 183 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 97844723895+260919263232*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 97844723895+260919263232*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe49 (t : Nat) : LiveNow (139314069753+371504185344*t) ∧ ¬Base (139314069753+371504185344*t) := by
  apply guardedSource 139314069753 371504185344 249 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 139314069753+371504185344*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 139314069753+371504185344*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe50 (t : Nat) : LiveNow (33059881785+88159684608*t) ∧ ¬Base (33059881785+88159684608*t) := by
  apply guardedSource 33059881785 88159684608 825 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 33059881785+88159684608*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 33059881785+88159684608*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe51 (t : Nat) : LiveNow (405874409845+463856467968*t) ∧ ¬Base (405874409845+463856467968*t) := by
  apply guardedSource 405874409845 463856467968 373 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 405874409845+463856467968*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 405874409845+463856467968*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe52 (t : Nat) : LiveNow (228304355511+260919263232*t) ∧ ¬Base (228304355511+260919263232*t) := by
  apply guardedSource 228304355511 260919263232 183 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 228304355511+260919263232*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 228304355511+260919263232*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe53 (t : Nat) : LiveNow (325066162425+371504185344*t) ∧ ¬Base (325066162425+371504185344*t) := by
  apply guardedSource 325066162425 371504185344 249 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 325066162425+371504185344*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 325066162425+371504185344*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem safe54 (t : Nat) : LiveNow (77139724089+88159684608*t) ∧ ¬Base (77139724089+88159684608*t) := by
  apply guardedSource 77139724089 88159684608 1849 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 77139724089+88159684608*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 77139724089+88159684608*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem fresh (i : Nat) (c : Cut i) : LiveNow i ∧ ¬Base i := by
  rcases c with ⟨p,t,rfl⟩
  cases p
  · exact safe0 t
  · exact safe5 t
  · exact safe8 t
  · exact safe12 t
  · exact safe15 t
  · exact safe18 t
  · exact safe21 t
  · exact safe32 t
  · exact safe36 t

theorem branch0_0 (t : Nat) (ih : Lower Base (2251+463856467968*t)) : Transfer (2251+463856467968*t) := by
  have p0 := ih (373+51539607552*t) (safe1 t).1 (safe1 t).2 (AutoRank.sound weights522 ⟨2251,463856467968,373,51539607552⟩ (by decide +kernel) t)
  have p1 := ih (373+77309411328*t) (safe2 t).1 (safe2 t).2 (AutoRank.sound weights522 ⟨2251,463856467968,373,77309411328⟩ (by decide +kernel) t)
  have p2 := ih (151+32614907904*t) (safe3 t).1 (safe3 t).2 (AutoRank.sound weights522 ⟨2251,463856467968,151,32614907904⟩ (by decide +kernel) t)
  have p3 := ih (261+57982058496*t) (safe4 t).1 (safe4 t).2 (AutoRank.sound weights522 ⟨2251,463856467968,261,57982058496⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2251,463856467968⟩) 30 (xp ⟨373,51539607552⟩) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨373,51539607552⟩) 33 (xp ⟨373,77309411328⟩) 32 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨373,77309411328⟩) 26 (xp ⟨151,32614907904⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨151,32614907904⟩) 16 (xp ⟨261,57982058496⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨261,57982058496⟩) 31 (yp ⟨2251,463856467968⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h4
  exact fun hx => (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))

theorem solved0 : Solves Base (Part .p0) := by
  rintro i ⟨t,rfl⟩ _ _
  exact branch0_0 t

theorem branch1_0 (t : Nat) (ih : Lower Base (2347+463856467968*t)) : Transfer (2347+463856467968*t) := by
  have p0 := ih (247+48922361856*t) (safe6 t).1 (safe6 t).2 (AutoRank.sound weights522 ⟨2347,463856467968,247,48922361856⟩ (by decide +kernel) t)
  have p1 := ih (135+27518828544*t) (safe7 t).1 (safe7 t).2 (AutoRank.sound weights522 ⟨2347,463856467968,135,27518828544⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2347,463856467968⟩) 8 (xp ⟨247,48922361856⟩) 0 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨247,48922361856⟩) 18 (xp ⟨135,27518828544⟩) 14 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨135,27518828544⟩) 22 (yp ⟨2347,463856467968⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem solved1 : Solves Base (Part .p1) := by
  rintro i ⟨t,rfl⟩ _ _
  exact branch1_0 t

theorem branch2_0 (t : Nat) (ih : Lower Base (2367+463856467968*t)) : Transfer (2367+463856467968*t) := by
  have p0 := ih (235+46438023168*t) (safe9 t).1 (safe9 t).2 (AutoRank.sound weights522 ⟨2367,463856467968,235,46438023168⟩ (by decide +kernel) t)
  have p1 := ih (397+78364164096*t) (safe10 t).1 (safe10 t).2 (AutoRank.sound weights522 ⟨2367,463856467968,397,78364164096⟩ (by decide +kernel) t)
  have p2 := ih (247+48922361856*t) (safe6 t).1 (safe6 t).2 (AutoRank.sound weights522 ⟨2367,463856467968,247,48922361856⟩ (by decide +kernel) t)
  have p3 := ih (249+48922361856*t) (safe11 t).1 (safe11 t).2 (AutoRank.sound weights522 ⟨2367,463856467968,249,48922361856⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2367,463856467968⟩) 28 (xp ⟨235,46438023168⟩) 12 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨235,46438023168⟩) 7 (xp ⟨397,78364164096⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨397,78364164096⟩) 13 (xp ⟨247,48922361856⟩) 25 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨247,48922361856⟩) 22 (xp ⟨249,48922361856⟩) 22 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨249,48922361856⟩) 5 (yp ⟨2367,463856467968⟩) 13 (by decide +kernel) t
  rw [yp_at,yp_at] at h4
  exact fun hx => (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))

theorem solved2 : Solves Base (Part .p2) := by
  rintro i ⟨t,rfl⟩ _ _
  exact branch2_0 t

theorem branch3_0 (t : Nat) (ih : Lower Base (2517+463856467968*t)) : Transfer (2517+463856467968*t) := by
  have p0 := ih (235+43486543872*t) (safe13 t).1 (safe13 t).2 (AutoRank.sound weights522 ⟨2517,463856467968,235,43486543872⟩ (by decide +kernel) t)
  have p1 := ih (223+41278242816*t) (safe14 t).1 (safe14 t).2 (AutoRank.sound weights522 ⟨2517,463856467968,223,41278242816⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2517,463856467968⟩) 26 (xp ⟨235,43486543872⟩) 21 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨235,43486543872⟩) 15 (xp ⟨223,41278242816⟩) 7 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨223,41278242816⟩) 12 (yp ⟨2517,463856467968⟩) 25 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem solved3 : Solves Base (Part .p3) := by
  rintro i ⟨t,rfl⟩ _ _
  exact branch3_0 t

theorem branch4_0 (t : Nat) (ih : Lower Base (2521+463856467968*t)) : Transfer (2521+463856467968*t) := by
  have p0 := ih (373+51539607552*t) (safe1 t).1 (safe1 t).2 (AutoRank.sound weights522 ⟨2521,463856467968,373,51539607552⟩ (by decide +kernel) t)
  have p1 := ih (373+57982058496*t) (safe16 t).1 (safe16 t).2 (AutoRank.sound weights522 ⟨2521,463856467968,373,57982058496⟩ (by decide +kernel) t)
  have p2 := ih (427+77309411328*t) (safe17 t).1 (safe17 t).2 (AutoRank.sound weights522 ⟨2521,463856467968,427,77309411328⟩ (by decide +kernel) t)
  have p3 := ih (235+43486543872*t) (safe13 t).1 (safe13 t).2 (AutoRank.sound weights522 ⟨2521,463856467968,235,43486543872⟩ (by decide +kernel) t)
  have p4 := ih (223+41278242816*t) (safe14 t).1 (safe14 t).2 (AutoRank.sound weights522 ⟨2521,463856467968,223,41278242816⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2521,463856467968⟩) 30 (xp ⟨373,51539607552⟩) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨373,51539607552⟩) 28 (xp ⟨373,57982058496⟩) 25 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨373,57982058496⟩) 28 (xp ⟨427,77309411328⟩) 30 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨427,77309411328⟩) 28 (xp ⟨235,43486543872⟩) 24 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨235,43486543872⟩) 15 (xp ⟨223,41278242816⟩) 7 (by decide +kernel) t
  rw [yp_at,xp_at] at h4
  have h5 := shift_meet (yp ⟨223,41278242816⟩) 17 (yp ⟨2521,463856467968⟩) 30 (by decide +kernel) t
  rw [yp_at,yp_at] at h5
  exact fun hx => (h5 (p4 (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))))

theorem solved4 : Solves Base (Part .p4) := by
  rintro i ⟨t,rfl⟩ _ _
  exact branch4_0 t

theorem branch5_0 (t : Nat) (ih : Lower Base (2571+463856467968*t)) : Transfer (2571+463856467968*t) := by
  have p0 := ih (219+38654705664*t) (safe19 t).1 (safe19 t).2 (AutoRank.sound weights522 ⟨2571,463856467968,219,38654705664⟩ (by decide +kernel) t)
  have p1 := ih (457+82556485632*t) (safe20 t).1 (safe20 t).2 (AutoRank.sound weights522 ⟨2571,463856467968,457,82556485632⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2571,463856467968⟩) 27 (xp ⟨219,38654705664⟩) 25 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨219,38654705664⟩) 32 (xp ⟨457,82556485632⟩) 22 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨457,82556485632⟩) 0 (yp ⟨2571,463856467968⟩) 12 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem solved5 : Solves Base (Part .p5) := by
  rintro i ⟨t,rfl⟩ _ _
  exact branch5_0 t

theorem branch6_0 (t : Nat) (ih : Lower Base (2395+927712935936*t)) : Transfer (2395+927712935936*t) := by
  have p0 := ih (373+51539607552*t) (safe1 t).1 (safe1 t).2 (AutoRank.sound weights522 ⟨2395,927712935936,373,51539607552⟩ (by decide +kernel) t)
  have p1 := ih (373+77309411328*t) (safe2 t).1 (safe2 t).2 (AutoRank.sound weights522 ⟨2395,927712935936,373,77309411328⟩ (by decide +kernel) t)
  have p2 := ih (373+154618822656*t) (safe22 t).1 (safe22 t).2 (AutoRank.sound weights522 ⟨2395,927712935936,373,154618822656⟩ (by decide +kernel) t)
  have p3 := ih (75+29386561536*t) (safe23 t).1 (safe23 t).2 (AutoRank.sound weights522 ⟨2395,927712935936,75,29386561536⟩ (by decide +kernel) t)
  have p4 := ih (223+86973087744*t) (safe24 t).1 (safe24 t).2 (AutoRank.sound weights522 ⟨2395,927712935936,223,86973087744⟩ (by decide +kernel) t)
  have p5 := ih (151+58773123072*t) (safe25 t).1 (safe25 t).2 (AutoRank.sound weights522 ⟨2395,927712935936,151,58773123072⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2395,927712935936⟩) 31 (xp ⟨373,51539607552⟩) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨373,51539607552⟩) 33 (xp ⟨373,77309411328⟩) 32 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨373,77309411328⟩) 33 (xp ⟨373,154618822656⟩) 34 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨373,154618822656⟩) 31 (xp ⟨75,29386561536⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨75,29386561536⟩) 0 (xp ⟨223,86973087744⟩) 19 (by decide +kernel) t
  rw [yp_at,xp_at] at h4
  have h5 := shift_meet (yp ⟨223,86973087744⟩) 23 (xp ⟨151,58773123072⟩) 5 (by decide +kernel) t
  rw [yp_at,xp_at] at h5
  have h6 := shift_meet (yp ⟨151,58773123072⟩) 11 (yp ⟨2395,927712935936⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h6
  exact fun hx => (h6 (p5 (h5 (p4 (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))))))

theorem branch6_1 (t : Nat) (ih : Lower Base (463856470363+927712935936*t)) : Transfer (463856470363+927712935936*t) := by
  have p0 := ih (25769804149+51539607552*t) (safe26 t).1 (safe26 t).2 (AutoRank.sound weights522 ⟨463856470363,927712935936,25769804149,51539607552⟩ (by decide +kernel) t)
  have p1 := ih (51539607925+103079215104*t) (safe27 t).1 (safe27 t).2 (AutoRank.sound weights522 ⟨463856470363,927712935936,51539607925,103079215104⟩ (by decide +kernel) t)
  have p2 := ih (77309411701+154618822656*t) (safe28 t).1 (safe28 t).2 (AutoRank.sound weights522 ⟨463856470363,927712935936,77309411701,154618822656⟩ (by decide +kernel) t)
  have p3 := ih (14693280843+29386561536*t) (safe29 t).1 (safe29 t).2 (AutoRank.sound weights522 ⟨463856470363,927712935936,14693280843,29386561536⟩ (by decide +kernel) t)
  have p4 := ih (43486544095+86973087744*t) (safe30 t).1 (safe30 t).2 (AutoRank.sound weights522 ⟨463856470363,927712935936,43486544095,86973087744⟩ (by decide +kernel) t)
  have p5 := ih (29386561687+58773123072*t) (safe31 t).1 (safe31 t).2 (AutoRank.sound weights522 ⟨463856470363,927712935936,29386561687,58773123072⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨463856470363,927712935936⟩) 31 (xp ⟨25769804149,51539607552⟩) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨25769804149,51539607552⟩) 33 (xp ⟨51539607925,103079215104⟩) 34 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨51539607925,103079215104⟩) 33 (xp ⟨77309411701,154618822656⟩) 32 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨77309411701,154618822656⟩) 31 (xp ⟨14693280843,29386561536⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨14693280843,29386561536⟩) 0 (xp ⟨43486544095,86973087744⟩) 19 (by decide +kernel) t
  rw [yp_at,xp_at] at h4
  have h5 := shift_meet (yp ⟨43486544095,86973087744⟩) 23 (xp ⟨29386561687,58773123072⟩) 5 (by decide +kernel) t
  rw [yp_at,xp_at] at h5
  have h6 := shift_meet (yp ⟨29386561687,58773123072⟩) 11 (yp ⟨463856470363,927712935936⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h6
  exact fun hx => (h6 (p5 (h5 (p4 (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))))))

theorem solved6 : Solves Base (Part .p6) := by
  rintro i ⟨t,rfl⟩ _ _
  by_cases h0 : t%2=0
  · have eq : origin .p6 t=2395+927712935936*(t/2) := by
      change 2395+463856467968*t=2395+927712935936*(t/2)
      omega
    rw [eq]
    exact branch6_0 (t/2)
  have eq : origin .p6 t=463856470363+927712935936*(t/2) := by
    change 2395+463856467968*t=463856470363+927712935936*(t/2)
    omega
  rw [eq]
  exact branch6_1 (t/2)
theorem branch7_0 (t : Nat) (ih : Lower Base (2557+927712935936*t)) : Transfer (2557+927712935936*t) := by
  have p0 := ih (151+55037657088*t) (safe33 t).1 (safe33 t).2 (AutoRank.sound weights522 ⟨2557,927712935936,151,55037657088⟩ (by decide +kernel) t)
  have p1 := ih (261+97844723712*t) (safe34 t).1 (safe34 t).2 (AutoRank.sound weights522 ⟨2557,927712935936,261,97844723712⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2557,927712935936⟩) 13 (xp ⟨151,55037657088⟩) 1 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨151,55037657088⟩) 16 (xp ⟨261,97844723712⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨261,97844723712⟩) 27 (yp ⟨2557,927712935936⟩) 35 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem branch7_1 (t : Nat) (ih : Lower Base (463856470525+927712935936*t)) : Transfer (463856470525+927712935936*t) := by
  have p0 := ih (27518828695+55037657088*t) (safe35 t).1 (safe35 t).2 (AutoRank.sound weights522 ⟨463856470525,927712935936,27518828695,55037657088⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨463856470525,927712935936⟩) 13 (xp ⟨27518828695,55037657088⟩) 1 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨27518828695,55037657088⟩) 23 (yp ⟨463856470525,927712935936⟩) 35 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  exact fun hx => (h1 (p0 (h0 hx)))

theorem solved7 : Solves Base (Part .p7) := by
  rintro i ⟨t,rfl⟩ _ _
  by_cases h0 : t%2=0
  · have eq : origin .p7 t=2557+927712935936*(t/2) := by
      change 2557+463856467968*t=2557+927712935936*(t/2)
      omega
    rw [eq]
    exact branch7_0 (t/2)
  have eq : origin .p7 t=463856470525+927712935936*(t/2) := by
    change 2557+463856467968*t=463856470525+927712935936*(t/2)
    omega
  rw [eq]
  exact branch7_1 (t/2)
theorem branch8_0 (t : Nat) (ih : Lower Base (2433+1855425871872*t)) : Transfer (2433+1855425871872*t) := by
  have p0 := ih (151+115964116992*t) (safe37 t).1 (safe37 t).2 (AutoRank.sound weights522 ⟨2433,1855425871872,151,115964116992⟩ (by decide +kernel) t)
  have p1 := ih (121+92876046336*t) (safe38 t).1 (safe38 t).2 (AutoRank.sound weights522 ⟨2433,1855425871872,121,92876046336⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2433,1855425871872⟩) 19 (xp ⟨151,115964116992⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨151,115964116992⟩) 13 (xp ⟨121,92876046336⟩) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨121,92876046336⟩) 19 (yp ⟨2433,1855425871872⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem branch8_1 (t : Nat) (ih : Lower Base (927712938369+1855425871872*t)) : Transfer (927712938369+1855425871872*t) := by
  have p0 := ih (57982058647+115964116992*t) (safe39 t).1 (safe39 t).2 (AutoRank.sound weights522 ⟨927712938369,1855425871872,57982058647,115964116992⟩ (by decide +kernel) t)
  have p1 := ih (17414258733+34828517376*t) (safe40 t).1 (safe40 t).2 (AutoRank.sound weights522 ⟨927712938369,1855425871872,17414258733,34828517376⟩ (by decide +kernel) t)
  have p2 : Transfer (44079842419+88159684608*t) := by
    by_cases dr : Base0Direct27.Direct (44079842419+88159684608*t)
    · exact Base0Direct27.transfer _ dr
    exact ih (44079842419+88159684608*t) (safe41 t dr).1 (safe41 t dr).2 (AutoRank.sound weights522 ⟨927712938369,1855425871872,44079842419,88159684608⟩ (by decide +kernel) t)
  have p3 := ih (146767085949+293534171136*t) (safe42 t).1 (safe42 t).2 (AutoRank.sound weights522 ⟨927712938369,1855425871872,146767085949,293534171136⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨927712938369,1855425871872⟩) 19 (xp ⟨57982058647,115964116992⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨57982058647,115964116992⟩) 16 (xp ⟨17414258733,34828517376⟩) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨17414258733,34828517376⟩) 9 (xp ⟨44079842419,88159684608⟩) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨44079842419,88159684608⟩) 8 (xp ⟨146767085949,293534171136⟩) 24 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨146767085949,293534171136⟩) 27 (yp ⟨927712938369,1855425871872⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at h4
  exact fun hx => (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))

theorem branch8_2 (t : Nat) (ih : Lower Base (463856470401+3710851743744*t)) : Transfer (463856470401+3710851743744*t) := by
  have p0 := ih (28991029399+231928233984*t) (safe43 t).1 (safe43 t).2 (AutoRank.sound weights522 ⟨463856470401,3710851743744,28991029399,231928233984⟩ (by decide +kernel) t)
  have p1 := ih (23219011705+185752092672*t) (safe44 t).1 (safe44 t).2 (AutoRank.sound weights522 ⟨463856470401,3710851743744,23219011705,185752092672⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨463856470401,3710851743744⟩) 19 (xp ⟨28991029399,231928233984⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨28991029399,231928233984⟩) 13 (xp ⟨23219011705,185752092672⟩) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨23219011705,185752092672⟩) 20 (yp ⟨463856470401,3710851743744⟩) 37 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem branch8_3 (t : Nat) (ih : Lower Base (2319282342273+3710851743744*t)) : Transfer (2319282342273+3710851743744*t) := by
  have p0 := ih (144955146391+231928233984*t) (safe45 t).1 (safe45 t).2 (AutoRank.sound weights522 ⟨2319282342273,3710851743744,144955146391,231928233984⟩ (by decide +kernel) t)
  have p1 := ih (366917714301+587068342272*t) (safe46 t).1 (safe46 t).2 (AutoRank.sound weights522 ⟨2319282342273,3710851743744,366917714301,587068342272⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨2319282342273,3710851743744⟩) 19 (xp ⟨144955146391,231928233984⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨144955146391,231928233984⟩) 32 (xp ⟨366917714301,587068342272⟩) 27 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨366917714301,587068342272⟩) 28 (yp ⟨2319282342273,3710851743744⟩) 37 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem branch8_4 (t : Nat) (ih : Lower Base (1391569406337+3710851743744*t)) : Transfer (1391569406337+3710851743744*t) := by
  have p0 := ih (173946175861+463856467968*t) (safe47 t).1 (safe47 t).2 (AutoRank.sound weights522 ⟨1391569406337,3710851743744,173946175861,463856467968⟩ (by decide +kernel) t)
  have p1 := ih (97844723895+260919263232*t) (safe48 t).1 (safe48 t).2 (AutoRank.sound weights522 ⟨1391569406337,3710851743744,97844723895,260919263232⟩ (by decide +kernel) t)
  have p2 := ih (139314069753+371504185344*t) (safe49 t).1 (safe49 t).2 (AutoRank.sound weights522 ⟨1391569406337,3710851743744,139314069753,371504185344⟩ (by decide +kernel) t)
  have p3 := ih (33059881785+88159684608*t) (safe50 t).1 (safe50 t).2 (AutoRank.sound weights522 ⟨1391569406337,3710851743744,33059881785,88159684608⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨1391569406337,3710851743744⟩) 33 (xp ⟨173946175861,463856467968⟩) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨173946175861,463856467968⟩) 28 (xp ⟨97844723895,260919263232⟩) 24 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨97844723895,260919263232⟩) 29 (xp ⟨139314069753,371504185344⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨139314069753,371504185344⟩) 19 (xp ⟨33059881785,88159684608⟩) 9 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨33059881785,88159684608⟩) 8 (yp ⟨1391569406337,3710851743744⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h4
  exact fun hx => (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))

theorem branch8_5 (t : Nat) (ih : Lower Base (3246995278209+3710851743744*t)) : Transfer (3246995278209+3710851743744*t) := by
  have p0 := ih (405874409845+463856467968*t) (safe51 t).1 (safe51 t).2 (AutoRank.sound weights522 ⟨3246995278209,3710851743744,405874409845,463856467968⟩ (by decide +kernel) t)
  have p1 := ih (228304355511+260919263232*t) (safe52 t).1 (safe52 t).2 (AutoRank.sound weights522 ⟨3246995278209,3710851743744,228304355511,260919263232⟩ (by decide +kernel) t)
  have p2 := ih (325066162425+371504185344*t) (safe53 t).1 (safe53 t).2 (AutoRank.sound weights522 ⟨3246995278209,3710851743744,325066162425,371504185344⟩ (by decide +kernel) t)
  have p3 := ih (77139724089+88159684608*t) (safe54 t).1 (safe54 t).2 (AutoRank.sound weights522 ⟨3246995278209,3710851743744,77139724089,88159684608⟩ (by decide +kernel) t)
  have h0 := shift_meet (xp ⟨3246995278209,3710851743744⟩) 33 (xp ⟨405874409845,463856467968⟩) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨405874409845,463856467968⟩) 28 (xp ⟨228304355511,260919263232⟩) 24 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨228304355511,260919263232⟩) 29 (xp ⟨325066162425,371504185344⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨325066162425,371504185344⟩) 19 (xp ⟨77139724089,88159684608⟩) 9 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨77139724089,88159684608⟩) 8 (yp ⟨3246995278209,3710851743744⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h4
  exact fun hx => (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))

theorem solved8 : Solves Base (Part .p8) := by
  rintro i ⟨t,rfl⟩ _ _
  by_cases h0 : t%4=0
  · have eq : origin .p8 t=2433+1855425871872*(t/4) := by
      change 2433+463856467968*t=2433+1855425871872*(t/4)
      omega
    rw [eq]
    exact branch8_0 (t/4)
  by_cases h1 : t%4=2
  · have eq : origin .p8 t=927712938369+1855425871872*(t/4) := by
      change 2433+463856467968*t=927712938369+1855425871872*(t/4)
      omega
    rw [eq]
    exact branch8_1 (t/4)
  by_cases h2 : t%8=1
  · have eq : origin .p8 t=463856470401+3710851743744*(t/8) := by
      change 2433+463856467968*t=463856470401+3710851743744*(t/8)
      omega
    rw [eq]
    exact branch8_2 (t/8)
  by_cases h3 : t%8=5
  · have eq : origin .p8 t=2319282342273+3710851743744*(t/8) := by
      change 2433+463856467968*t=2319282342273+3710851743744*(t/8)
      omega
    rw [eq]
    exact branch8_3 (t/8)
  by_cases h4 : t%8=3
  · have eq : origin .p8 t=1391569406337+3710851743744*(t/8) := by
      change 2433+463856467968*t=1391569406337+3710851743744*(t/8)
      omega
    rw [eq]
    exact branch8_4 (t/8)
  have eq : origin .p8 t=3246995278209+3710851743744*(t/8) := by
    change 2433+463856467968*t=3246995278209+3710851743744*(t/8)
    omega
  rw [eq]
  exact branch8_5 (t/8)

theorem solved : Solves Base Cut := by
  apply RankedUnion.union Part
  intro p
  cases p
  · exact solved0
  · exact solved1
  · exact solved2
  · exact solved3
  · exact solved4
  · exact solved5
  · exact solved6
  · exact solved7
  · exact solved8

theorem together : Solves Base (fun i => SixGate.Cut i ∨ Cut i) := by
  rintro i (prior | here)
  · exact SixGate.solved i prior
  · exact solved i here

def AllRemoved (i : Nat) := Base i ∨ SixGate.Cut i ∨ Cut i

theorem remaining_iff : Rest Blind2.Removed ↔ Rest AllRemoved :=
  PortV7TerminalWideUnion.remaining_iff.trans (RankedUnion.cut together)

theorem convergence_iff : (∀ n : Nat, 0 < n → Converges n) ↔ Rest AllRemoved :=
  CollatzResidualBase0Rank0P53Blind2.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Blind2.Removed i ∧ AllRemoved i) ↔
      (PortV7TerminalWideUnion.Candidate i ∨ SixGate.Cut i ∨ Cut i) := by
  constructor
  · rintro ⟨hl,old,(base|new)⟩
    · exact .inl ((PortV7TerminalWideUnion.exact_delta i).mp ⟨hl,old,base⟩)
    · exact .inr new
  · rintro (prior|six|new)
    · obtain ⟨hl,ho,h⟩ := (PortV7TerminalWideUnion.exact_delta i).mpr prior
      exact ⟨hl,ho,.inl h⟩
    · obtain ⟨hl,ho⟩ := SixGate.fresh i six
      exact ⟨hl,fun h => ho (.inl h),.inr (.inl six)⟩
    · obtain ⟨hl,ho⟩ := fresh i new
      exact ⟨hl,fun h => ho (.inl h),.inr (.inr new)⟩

theorem disjoint (i : Nat) (c : Cut i) :
    ¬PortV7TerminalWideUnion.Candidate i ∧ ¬SixGate.Cut i := by
  refine ⟨fun h => (fresh i c).2 (.inr h), ?_⟩
  rintro ⟨p,t,rfl⟩
  obtain ⟨q,u,eq⟩ := c
  have eq' := congrArg (fun x : Nat => x%2048) eq
  cases p <;> cases q <;> simp only [SixGate.origin,origin] at eq' <;> omega

theorem cross2571 (t : Nat) (lo : Lower Base (2571+463856467968*t)) :
    Transfer (2571+463856467968*t) := branch5_0 t lo

#print axioms cross2571
#print axioms disjoint
#print axioms exact_delta
#print axioms convergence_iff
end RankGate
