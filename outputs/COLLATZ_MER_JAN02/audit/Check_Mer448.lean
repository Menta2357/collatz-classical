import Mer448
#print axioms Mer448.cover
#print axioms Mer448.unionSum
#print axioms Mer448.unionBound
#print axioms Mer448.mono
#print axioms Mer448.concentration
#print axioms Mer448.splitSum
#print axioms Mer448.windows
#check Mer448.concentration
#check Mer448.windows
example : 25*(47*3072+48*(61*6697-1)) = 1536*(48*6697+47)+192 := by decide
example : 25*(47*3072+48*(61*6698-1))+336 = 1536*(48*6698+47) := by decide
example (c : Mer447.Word → Nat) (w : Mer447.Word) (b : Nat) :
    Mer448.majorant c b w = 47*3072 +
      Mer448.sums (48*b) (fun i => c ((w.drop i).take 48)) :=
  congrArg (47*3072 + ·) (Mer448.windows c b w)
