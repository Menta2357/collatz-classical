import GapFifteenExact
namespace GapFifteenExactControls
open Lean
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 150000000
local elab "path15 " p:str : term =>
  let nm := Name.num (Name.str (Name.str Name.anonymous "_private") "GapFifteenControl") 0
  return mkConst (Name.str (Name.str nm "GapFifteenControl") p.getString)

theorem control85 (h : Nat) : ∃ t H, ∀ z, let s := t+2^H*z
    (121+729*(146903008945+282429536481*s))%2^(h+1)=2^h ∧ Transfer (32382776148659011669+62257761248769736704*s) := by
  obtain ⟨t,H,e⟩ := GapFifteenExact.selectExact h 146903008945 282429536481 (by decide)
  refine ⟨t,H,?_⟩
  intro z
  let s := t+2^H*z
  refine ⟨(e z).1,?_⟩
  change Transfer (32382776148659011669+62257761248769736704*s)
  apply GapSevenPort.via (k:=51) (u:=7+48*(146903008945+282429536481*s))
  · rw [((path15 "paX") s).1]; omega
  · rw [((path15 "paY") s).1]; omega
  rw [show 1+2*(7+48*(146903008945+282429536481*s))=15+96*(146903008945+282429536481*s) by omega]
  exact GapFifteenControl.fromMeet _ H (e z).2

#print axioms control85
theorem control1107 (h : Nat) : ∃ t H, ∀ z, let s := t+2^H*z
    (121+729*(13317889830370+22876792454961*s))%2^(h+1)=2^h ∧ Transfer (395879001049147702297683+680020773533228910772224*s) := by
  obtain ⟨t,H,e⟩ := GapFifteenExact.selectExact h 13317889830370 22876792454961 (by decide)
  refine ⟨t,H,?_⟩
  intro z
  let s := t+2^H*z
  refine ⟨(e z).1,?_⟩
  change Transfer (395879001049147702297683+680020773533228910772224*s)
  apply GapSevenPort.via (k:=66) (u:=7+48*(13317889830370+22876792454961*s))
  · rw [((path15 "p1107X") s).1]; omega
  · rw [((path15 "p1107Y") s).1]; omega
  rw [show 1+2*(7+48*(13317889830370+22876792454961*s))=15+96*(13317889830370+22876792454961*s) by omega]
  exact GapFifteenControl.fromMeet _ H (e z).2

#print axioms control1107
end GapFifteenExactControls
