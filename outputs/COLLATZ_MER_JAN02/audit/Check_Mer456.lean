import Mer456
open Mer455 Mer456
#print axioms Mer456.shift
#print axioms Mer456.labels
#print axioms Mer456.combine
#print axioms Mer456.linear
#print axioms Mer456.extract
#print axioms Mer456.priceBound
#print axioms Mer456.digit
#check Mer456.labels
#check Mer456.linear
#check Mer456.digit
example : (2^48)*C<B-1 := by decide
example : packedSum (2187*B+209) (1*B+310)
    [(0,false),(1,true),(1,true)] / B^1 % B = 2187+310+310 := by decide
example : packedSum 2187 1 [(0,true),(0,false)] / B^0 % B = 2188 := by decide
