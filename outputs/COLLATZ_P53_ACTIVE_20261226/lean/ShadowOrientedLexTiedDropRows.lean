import ShadowOrientedLexTiedDrop
namespace ShadowOrientedLexTiedDropRows
open ShadowOrientedLexTiedDrop ShadowOrientedRegionLexMinimum
open Phase85Unweighted
set_option maxHeartbeats 1500000
def rows : List Row := [
  ⟨⟨2,3⟩,⟨3,4⟩,[⟨.backward,⟨5,6⟩⟩,⟨.backward,⟨3,4⟩⟩]⟩,
  ⟨⟨2,4⟩,⟨2,3⟩,[⟨.forward,⟨4,6⟩⟩,⟨.forward,⟨2,3⟩⟩]⟩,
  ⟨⟨1,8⟩,⟨1,6⟩,[⟨.forward,⟨8,36⟩⟩,⟨.forward,⟨4,18⟩⟩,⟨.forward,⟨2,9⟩⟩,⟨.backward,⟨1,6⟩⟩]⟩,
  ⟨⟨8,16⟩,⟨10,18⟩,[⟨.forward,⟨13,24⟩⟩,⟨.forward,⟨20,36⟩⟩,⟨.forward,⟨10,18⟩⟩]⟩,
  ⟨⟨11,16⟩,⟨13,18⟩,[⟨.forward,⟨53,72⟩⟩,⟨.forward,⟨80,108⟩⟩,⟨.forward,⟨40,54⟩⟩,⟨.forward,⟨20,27⟩⟩,⟨.backward,⟨13,18⟩⟩]⟩,
  ⟨⟨12,16⟩,⟨19,24⟩,[⟨.forward,⟨19,24⟩⟩]⟩,
  ⟨⟨10,18⟩,⟨16,27⟩,[⟨.forward,⟨16,27⟩⟩]⟩,
  ⟨⟨12,18⟩,⟨19,27⟩,[⟨.forward,⟨19,27⟩⟩]⟩,
  ⟨⟨16,18⟩,⟨25,27⟩,[⟨.forward,⟨25,27⟩⟩]⟩,
  ⟨⟨12,24⟩,⟨19,36⟩,[⟨.forward,⟨19,36⟩⟩]⟩,
  ⟨⟨16,24⟩,⟨25,36⟩,[⟨.forward,⟨25,36⟩⟩]⟩,
  ⟨⟨6,27⟩,⟨7,32⟩,[⟨.backward,⟨13,54⟩⟩,⟨.backward,⟨26,108⟩⟩,⟨.backward,⟨17,72⟩⟩,⟨.backward,⟨11,48⟩⟩,⟨.backward,⟨7,32⟩⟩]⟩,
  ⟨⟨5,32⟩,⟨5,27⟩,[⟨.forward,⟨26,144⟩⟩,⟨.forward,⟨13,72⟩⟩,⟨.forward,⟨20,108⟩⟩,⟨.forward,⟨10,54⟩⟩,⟨.forward,⟨5,27⟩⟩]⟩,
  ⟨⟨16,32⟩,⟨25,48⟩,[⟨.forward,⟨25,48⟩⟩]⟩,
  ⟨⟨20,32⟩,⟨31,48⟩,[⟨.forward,⟨31,48⟩⟩]⟩,
  ⟨⟨24,36⟩,⟨37,54⟩,[⟨.forward,⟨37,54⟩⟩]⟩,
  ⟨⟨18,54⟩,⟨28,81⟩,[⟨.forward,⟨28,81⟩⟩]⟩,
  ⟨⟨22,54⟩,⟨34,81⟩,[⟨.forward,⟨34,81⟩⟩]⟩,
  ⟨⟨36,54⟩,⟨55,81⟩,[⟨.forward,⟨55,81⟩⟩]⟩,
  ⟨⟨40,54⟩,⟨61,81⟩,[⟨.forward,⟨61,81⟩⟩]⟩,
  ⟨⟨7,64⟩,⟨10,81⟩,[⟨.forward,⟨35,288⟩⟩,⟨.forward,⟨53,432⟩⟩,⟨.forward,⟨80,648⟩⟩,⟨.forward,⟨40,324⟩⟩,⟨.forward,⟨20,162⟩⟩,⟨.forward,⟨10,81⟩⟩]⟩,
  ⟨⟨21,64⟩,⟨28,81⟩,[⟨.forward,⟨98,288⟩⟩,⟨.forward,⟨49,144⟩⟩,⟨.forward,⟨74,216⟩⟩,⟨.forward,⟨37,108⟩⟩,⟨.forward,⟨56,162⟩⟩,⟨.forward,⟨28,81⟩⟩]⟩,
  ⟨⟨29,64⟩,⟨38,81⟩,[⟨.forward,⟨134,288⟩⟩,⟨.forward,⟨67,144⟩⟩,⟨.forward,⟨101,216⟩⟩,⟨.forward,⟨152,324⟩⟩,⟨.forward,⟨76,162⟩⟩,⟨.forward,⟨38,81⟩⟩]⟩,
  ⟨⟨32,64⟩,⟨49,96⟩,[⟨.forward,⟨49,96⟩⟩]⟩,
  ⟨⟨36,64⟩,⟨55,96⟩,[⟨.forward,⟨55,96⟩⟩]⟩,
  ⟨⟨67,192⟩,⟨86,243⟩,[⟨.forward,⟨305,864⟩⟩,⟨.forward,⟨458,1296⟩⟩,⟨.forward,⟨229,648⟩⟩,⟨.forward,⟨344,972⟩⟩,⟨.forward,⟨172,486⟩⟩,⟨.forward,⟨86,243⟩⟩]⟩,
  ⟨⟨195,576⟩,⟨248,729⟩,[⟨.forward,⟨881,2592⟩⟩,⟨.forward,⟨1322,3888⟩⟩,⟨.forward,⟨661,1944⟩⟩,⟨.forward,⟨992,2916⟩⟩,⟨.forward,⟨496,1458⟩⟩,⟨.forward,⟨248,729⟩⟩]⟩,
  ⟨⟨387,576⟩,⟨491,729⟩,[⟨.forward,⟨1745,2592⟩⟩,⟨.forward,⟨2618,3888⟩⟩,⟨.forward,⟨1309,1944⟩⟩,⟨.forward,⟨1964,2916⟩⟩,⟨.forward,⟨982,1458⟩⟩,⟨.forward,⟨491,729⟩⟩]⟩,
  ⟨⟨579,1728⟩,⟨734,2187⟩,[⟨.forward,⟨2609,7776⟩⟩,⟨.forward,⟨3914,11664⟩⟩,⟨.forward,⟨1957,5832⟩⟩,⟨.forward,⟨2936,8748⟩⟩,⟨.forward,⟨1468,4374⟩⟩,⟨.forward,⟨734,2187⟩⟩]⟩,
  ⟨⟨1155,1728⟩,⟨1463,2187⟩,[⟨.forward,⟨5201,7776⟩⟩,⟨.forward,⟨7802,11664⟩⟩,⟨.forward,⟨3901,5832⟩⟩,⟨.forward,⟨5852,8748⟩⟩,⟨.forward,⟨2926,4374⟩⟩,⟨.forward,⟨1463,2187⟩⟩]⟩,
  ⟨⟨1728,1728⟩,⟨2593,2592⟩,[⟨.forward,⟨2593,2592⟩⟩]⟩,
  ⟨⟨1731,1728⟩,⟨2192,2187⟩,[⟨.forward,⟨7793,7776⟩⟩,⟨.forward,⟨11690,11664⟩⟩,⟨.forward,⟨5845,5832⟩⟩,⟨.forward,⟨8768,8748⟩⟩,⟨.forward,⟨4384,4374⟩⟩,⟨.forward,⟨2192,2187⟩⟩]⟩,
  ⟨⟨1732,1728⟩,⟨2599,2592⟩,[⟨.forward,⟨2599,2592⟩⟩]⟩
]
theorem ok : rows.all valid=true := by decide +kernel
def fits (j : Nat) (s : Row) : Bool := decide (0<s.j.d ∧ s.j.a≤j ∧ (j-s.j.a)%s.j.d=0)
def covered (j : Nat) : Bool := rows.any (fits j)
theorem exclude (j : Nat) (hc : covered j=true) : ¬LMin (9*j+6) true := by
  obtain ⟨s,hm,H⟩:=List.any_eq_true.mp hc
  simp only [fits,decide_eq_true_eq] at H
  let t:=(j-s.j.a)/s.j.d
  have E := Nat.mod_add_div (j-s.j.a) s.j.d
  rw [H.2.2,Nat.zero_add] at E
  have J : s.j.at t=j := by unfold Prog.at t; omega
  have X := excludeRow s (List.all_eq_true.mp ok s hm) t
  rwa [J] at X
end ShadowOrientedLexTiedDropRows
