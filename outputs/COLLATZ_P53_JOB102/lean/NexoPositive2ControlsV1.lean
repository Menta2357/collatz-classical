import NexoPositive2LiftV1
namespace Positive2Controls
open CommonReverse9 Positive2Lift
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def w167 : Nat := 3038509016765479197867690650968174143389354772868314054197530745404630532022984690448283
theorem w167Iter : iter 1488 w167=2 := by decide +kernel
theorem w167Odds : odds 1488 w167=756 := by decide +kernel
#print axioms w167Iter
#print axioms w167Odds
def z167 : Nat := 3038509016765479197867690650968174143389354772868314054197530745404630532022984690448277
theorem z167Iter : iter 1472 z167=2 := by decide +kernel
theorem z167Odds : odds 1472 z167=746 := by decide +kernel
#print axioms z167Iter
#print axioms z167Odds
def z1021 : Nat := 95029240631818901073107784320299849048595569
theorem z1021Iter : iter 521 z1021=2 := by decide +kernel
theorem z1021Odds : odds 521 z1021=237 := by decide +kernel
#print axioms z1021Iter
#print axioms z1021Odds
def h1021 : Nat := 2565789497059110328973910176648095924312080362
theorem h1021Iter : iter 792 h1021=2 := by decide +kernel
theorem h1021Odds : odds 792 h1021=405 := by decide +kernel
#print axioms h1021Iter
#print axioms h1021Odds
end Positive2Controls
