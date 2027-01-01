import Mer458
open Mer457 Mer458
#print axioms Mer458.pascal
#print axioms Mer458.zero
#print axioms Mer458.tracksRow
#print axioms Mer458.few48
#print axioms Mer458.averageLimit
#print axioms Mer458.average
#check Mer458.few48
#check Mer458.average
#check Mer458.averageLimit
example : (row 7).h = 128 := by decide
example : (row 8).h = 255 := by decide
example : 16877137524839997 + 3072*87825941 + 11091276508611 = 60*2^48 := by decide
example : 16888228801348608 + 3072*87825941 = 60*2^48 := by decide
example : 60*2^48 < 16888228801348609 + 3072*87825941 := by decide
