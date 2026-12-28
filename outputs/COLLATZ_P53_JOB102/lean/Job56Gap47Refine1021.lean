import Job56Gap47Bank1021
namespace Gap47Refine1021
open Gap47Bank1021 Phase85Unweighted
set_option maxHeartbeats 6000000
def split (r : Row) (c m : Nat) : Row := ⟨r.a+r.d*c,r.d*m,r.k⟩
def selected (r : Row) (m : Nat) := (List.range m).filter (fun c => decide (OK (split r c m)))
#eval Q19Point.congested (J row53)
#eval Q19Point.congested (J row43)
#eval Q19Point.congested (J row109)
#eval Q19Point.congested (J row91)
#eval selected row53 32
#eval selected row43 32
#eval selected row109 8
#eval selected row91 8
theorem sound (r : Row) (u : Nat) (ok : OK r) (get : Rest28Triple.Get (Q19Second.org (t r u))) :
    CollatzCharacterBridge.CoberturaInverted.Transfer (Q19Second.org (t r u)) :=
  Gap47Bank1021.paid r u ok get
end Gap47Refine1021
