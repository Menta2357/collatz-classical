import Entrada545875Exact
namespace GapSkewFastScreen
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
structure Row where
  a : Nat
  d : Nat
  j : Nat
  e : Nat
def rows : List Row := [⟨58594044850075096147,63107160369505763328,87002137086825703,93703341895520256⟩, ⟨2498791188292195411,189321481108517289984,3710277624141031,281110025686560768⟩, ⟨289986966204929561683,567964443325551869952,430581057370399975,843330077059682304⟩, ⟨23774176091509904467,63107160369505763328,35300586138613843,93703341895520256⟩, ⟨30786082799232767059,189321481108517289984,45712068571449427,281110025686560768⟩, ⟨318274257815870133331,567964443325551869952,472582848317708371,843330077059682304⟩]
def ok (r : Row) : Bool :=
  Entrada545875Exact.good r.a r.d r.j r.e &&
  decide (r.j%Nat.gcd r.e 2048 ≠ 1107%Nat.gcd r.e 2048)

#eval rows.map ok
theorem exactScreen : rows.map ok = [false,false,false,true,true,true] := by decide +kernel
#eval rows.map (fun r => GapSeven205Compose.masks.filter fun (m,b) => r.j%Nat.gcd r.e m=b%Nat.gcd r.e m)
#eval rows.map (fun r => decide (Entrada545875Exact.AffineFlex r.j r.e))
#eval rows.map (fun r => AutoRank.check P53Balance.weights522 ⟨r.a,r.d,r.j,r.e⟩)
#print axioms exactScreen
end GapSkewFastScreen
