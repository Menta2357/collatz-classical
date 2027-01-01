import Mer452
open Mer452 Mer450
#print axioms Mer452.dictionary
#print axioms Mer452.bounded
#print axioms Mer452.budget
#print axioms Mer452.kraftPrice
#print axioms Mer452.minimal
#print axioms Mer452.multiplicity
#print axioms Mer452.lowCost
#check Mer452.dictionary
#check Mer452.lowCost
example : pay (fun _ => (0,false)) false 1 = 11 := by decide
example : pay (fun _ => (0,true)) false 1 = 4085 := by decide
example : fee (table (fun _ => (8,true))) false 7 = 209 := by decide
example : fee (table (fun _ => (8,true))) true 7 = 310 := by decide
example : (6*25+24)/25 = 6 := by decide
example : (6*26+24)/25 = 7 := by decide
