import CoberturaV4LayerAOdd
import CoberturaV4LayerAEven
import CoberturaV4LayerB

namespace CollatzCharacterBridge.CoberturaV4Mod256

open CoberturaV4Kernel

theorem layerA_at (v : Nat) : CoberturaV4LayerB.LayerAAt v := by
  intro z multiple bound ih region
  by_cases zero : z=0
  · subst z
    exact ⟨0,rfl⟩
  exact CoberturaV4LayerAEven.layerA ih region CoberturaV4LayerAOdd.layer_odd
    z (by omega) multiple bound

/-- The right orbit converges assuming smaller forward transfers and
the separately stated convergence region. No convergence premise on X. -/
theorem convergesRight (m : Nat) (ih : IH (256*m+4)) (region : Region (256*m+4)) :
    C (Y (256*m+4)) :=
  CoberturaV4LayerB.convergesRight m ih region (layerA_at _)

theorem residue_convergesRight {v : Nat} (residue : v%256=4)
    (ih : IH v) (region : Region v) : C (Y v) := by
  have vEq : v=256*(v/256)+4 := by omega
  exact vEq.symm ▸ convergesRight (v/256) (vEq ▸ ih) (vEq ▸ region)

theorem residue_transfer {v : Nat} (residue : v%256=4)
    (ih : IH v) (region : Region v) : Transfer v :=
  fun _ => residue_convergesRight residue ih region

/-- Without the regional premise a failure in this residue forces a
regional source that itself fails to reach one. -/
theorem failure_in_region {v : Nat} (residue : v%256=4)
    (ih : IH v) (failure : ¬C (Y v)) :
    ∃ s, 0<s ∧ 171*(s+1)<v ∧ ¬C s := by
  apply Classical.byContradiction
  intro h
  have region : Region v := fun s pos bound =>
    Classical.byContradiction (fun bad => h ⟨s,pos,bound,bad⟩)
  exact failure (residue_convergesRight residue ih region)

/-- For the odd-run method used by the existing Sharpe port, the
numerical regional inequality need not price the physical request.
The two histories here verify which request the method encounters. -/
theorem sharpe_linear_cutoff_obstruction :
    let s := 2^23-1
    let v := 1434451969
    let t := 2615088300
    171*(s+1)<v ∧ v≤t ∧ 36*t+27=3^23 ∧
      TerrasClock.orbit (s-1) 25=X t ∧ TerrasClock.orbit s 25=Y t := by
  decide

end CollatzCharacterBridge.CoberturaV4Mod256
