import ShadowOrientedNegativeTailThreeFull214
import ShadowOrientedNegativeTailResidualSeven
namespace ShadowOrientedNegativeTailResidualFour214V2
open Phase85Unweighted ShadowOrientedPrice43NarrowDual
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def root0 : Prog := ⟨52656145834278593348959013841835216159447547700274555627155488759,78984218751417890023438520762752824239171321550411833440733233152⟩
def target0 : Prog := ⟨13343636893422532047254623067435621791359407519045643862271852542,20015455340133798070881934601153432687039111278568465793407778816⟩
def path0 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨105312291668557186697918027683670432318895095400549111254310977519,157968437502835780046877041525505648478342643100823666881466466304⟩ 0 1,
  .edge ⟨.lift ⟨35104097222852395565972675894556810772965031800183037084770325839,52656145834278593348959013841835216159447547700274555627155488768⟩,⟨947810625017014680281262249153033890870055858604942001288798797673,1421715937525522020421893373729550836305083787907413001933198196736⟩⟩,
  .physical ⟨3598718466861477614192917602252925554397243338140639161143407934920,5398077700292216421289376403379388331595865007210958741715111903232⟩ 6 0,
  .physical ⟨13343636893422532047254623067435621791359407519045643862271852542,20015455340133798070881934601153432687039111278568465793407778816⟩ 16 0]
theorem exclude0 (t : Nat) : ¬WMin (root0.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root0 target0 true path0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

open ShadowOrientedRegionLexMinimum

theorem exclude9phase {h c : Nat} (hh : 214≤h)
    (guard : (2^(h-214)*c)%3=2) : ¬WMin (2^h*c-9) true := by
  let w:=2^(h-214)*c
  have E : w=2+3*(w/3) := by change w%3=2 at guard; omega
  have D : 2^h*c=26328072917139296674479506920917608079723773850137277813577744384*w := by
    calc
      2^h*c = 2^(214+(h-214))*c := congrArg (fun z : Nat => 2^z*c) (by omega)
      _ = 26328072917139296674479506920917608079723773850137277813577744384*w := by unfold w; rw [Nat.pow_add,show (2:Nat)^214=26328072917139296674479506920917608079723773850137277813577744384 by decide +kernel,Nat.mul_assoc]
  have H := exclude0 (w/3)
  change ¬WMin (52656145834278593348959013841835216159447547700274555627155488759+78984218751417890023438520762752824239171321550411833440733233152*(w/3)) true at H
  rw [D,E]
  have Q : 26328072917139296674479506920917608079723773850137277813577744384*(2+3*(w/3))-9=52656145834278593348959013841835216159447547700274555627155488759+78984218751417890023438520762752824239171321550411833440733233152*(w/3) := by omega
  rw [Q]
  exact H

theorem forward {r h c : Nat} (rp : 0<r) (rh : r≤8192) (hh : 214≤h) (cp : 0<c)
    (LM : WMin (2^h*c-r) false) :
    r=1 ∧ c%27≠0 ∧ (2^(h-16)*c)%3≠1 := by
  have E := ShadowOrientedNegativeTailResidualSeven.forward rp rh hh cp LM
  have R : r=1 := by
    by_cases H : r=1
    · exact H
    · have rr : r=2 := by omega
      subst r
      exact False.elim (ShadowOrientedNegativeTailThreeFull214.all2F hh cp LM)
  exact ⟨R,E.2 R⟩

theorem reverse {r h c : Nat} (rp : 0<r) (rh : r≤8192) (hh : 214≤h) (cp : 0<c)
    (LM : LMin (2^h*c-r) true) :
    (r=1 ∨ r=2 ∨ r=9) ∧ (r=1 → c%729≠0) ∧ (r=2 → c%27≠0) ∧
    (r=9 → (2^(h-214)*c)%3≠2) ∧ (2^h*c-r)%9≠6 := by
  have E := ShadowOrientedNegativeTailResidualSeven.reverse rp rh hh cp LM
  have A : r≠11 := by
    intro N; subst r
    exact ShadowOrientedNegativeTailThreeFull214.all11R hh cp LM.1
  have B : r≠12 := by
    intro N; subst r
    exact ShadowOrientedNegativeTailThreeFull214.all12R hh cp LM.1
  refine ⟨by omega,E.2.1,E.2.2.1,?_,E.2.2.2.2⟩
  intro N G; subst r
  exact exclude9phase hh G LM.1
end ShadowOrientedNegativeTailResidualFour214V2
