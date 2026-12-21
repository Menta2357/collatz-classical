import GapSeven205WideMod3
namespace GapSeven205WideLane2
open Lean
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open GapSeven205WideCollision (b)
set_option maxHeartbeats 150000000

local elab "extOld(" p:str ")" : term =>
  let nm := ((Name.str (Name.num (Name.str (Name.str Name.anonymous "_private") "GapSeven205Union") 0) "GapSeven205Union"))
  return mkConst (Name.str nm p.getString)

local elab "giveOld(" p:str ")" : term =>
  let nm := ((Name.str (Name.num (Name.str (Name.str Name.anonymous "_private") "GapSeven205ExteriorBase") 0) "GapSeven205ExteriorBase"))
  return mkConst (Name.str nm p.getString)

private theorem mainOutside (ext : GapSeven205Union.Exterior) (t : Nat)
    (ht : t%268435456 ≠ 79169533) : Transfer (b t) := by
  have hn : ¬ Phase1107GuardedCandidate.Cut (b t) := fun hc => ht ((GapSeven205WideCollision.hit_iff t).mp hc)
  have leaf := GapSeven205WideMod3.leaf ext (j:=b t)
    (by unfold b; omega) (by unfold b; omega) (by unfold b; omega) hn
  unfold b at leaf ⊢
  let c : Nat := 256717880430739
  let d : Nat := 488038239039168
  exact giveOld("give") leaf
    (P53Flex.affineFlex c d t (by unfold P53Flex.AffineFlex c d; decide +kernel))
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp
      (show GapSeven205Compose.masks.all (fun p => decide (c % Nat.gcd d p.1 ≠ p.2 % Nat.gcd d p.1))=true by decide +kernel) (m,r) mem)))
    (giveOld("retain") t (by decide +kernel))

theorem transfer2 (t : Nat) (ext : GapSeven205Union.Exterior) :
    Transfer (1047962506519215341653+1992248359960631574528*t) := by
  by_cases ht : t%268435456 =79169533
  · have e : t=79169533+268435456*(t/268435456) := by omega
    rw [e]
    rw [show (1047962506519215341653+1992248359960631574528*(79169533+268435456*(t/268435456))) =
      (157725373326061606659651797077+534790096971284278756421664768*(t/268435456)) by omega]
    exact GapSeven205WideRare.closeRare (t/268435456) (extOld("anchors") ext)
  · rw [show (1047962506519215341653+1992248359960631574528*t)=
      (51838326538899554389+498062089990157893632*(2+4*t)) by omega]
    apply GapSeven205WidePilot.fromB
    rw [show 12698760911155+122009559759792*(2+4*t)=b t by unfold b; omega]
    exact mainOutside ext t ht

#print axioms transfer2
end GapSeven205WideLane2
