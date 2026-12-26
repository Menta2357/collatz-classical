import ShadowOrientedLexTiedExtra
namespace ShadowOrientedLexTiedExtraRows
open ShadowOrientedLexTiedDrop ShadowOrientedLexTiedExtra ShadowOrientedRegionLexMinimum
open ShadowOrientedLexTiedDropRows (fits)
open Phase85Unweighted
set_option maxHeartbeats 1500000
def rows : List Row := [
  ⟨⟨5,8⟩,⟨2,3⟩,[⟨.forward,⟨26,36⟩⟩,⟨.forward,⟨13,18⟩⟩,⟨.forward,⟨20,27⟩⟩,⟨.drop ⟨0,1⟩,⟨2,3⟩⟩]⟩,
  ⟨⟨1,9⟩,⟨1,6⟩,[⟨.backward,⟨10,54⟩⟩,⟨.backward,⟨20,108⟩⟩,⟨.drop ⟨0,4⟩,⟨2,12⟩⟩,⟨.forward,⟨1,6⟩⟩]⟩,
  ⟨⟨6,9⟩,⟨2,3⟩,[⟨.drop ⟨0,1⟩,⟨2,3⟩⟩]⟩,
  ⟨⟨3,16⟩,⟨2,9⟩,[⟨.forward,⟨17,72⟩⟩,⟨.forward,⟨26,108⟩⟩,⟨.forward,⟨13,54⟩⟩,⟨.forward,⟨20,81⟩⟩,⟨.drop ⟨0,3⟩,⟨2,9⟩⟩]⟩,
  ⟨⟨4,16⟩,⟨5,18⟩,[⟨.lift ⟨4,16⟩,⟨128,432⟩⟩,⟨.forward,⟨64,216⟩⟩,⟨.forward,⟨32,108⟩⟩,⟨.forward,⟨16,54⟩⟩,⟨.forward,⟨8,27⟩⟩,⟨.backward,⟨5,18⟩⟩]⟩,
  ⟨⟨4,27⟩,⟨4,24⟩,[⟨.backward,⟨28,162⟩⟩,⟨.backward,⟨56,324⟩⟩,⟨.backward,⟨37,216⟩⟩,⟨.backward,⟨74,432⟩⟩,⟨.drop ⟨2,16⟩,⟨8,48⟩⟩,⟨.forward,⟨4,24⟩⟩]⟩,
  ⟨⟨12,27⟩,⟨11,24⟩,[⟨.backward,⟨76,162⟩⟩,⟨.backward,⟨152,324⟩⟩,⟨.backward,⟨101,216⟩⟩,⟨.drop ⟨3,8⟩,⟨11,24⟩⟩]⟩,
  ⟨⟨18,27⟩,⟨8,12⟩,[⟨.backward,⟨37,54⟩⟩,⟨.backward,⟨74,108⟩⟩,⟨.drop ⟨2,4⟩,⟨8,12⟩⟩]⟩,
  ⟨⟨21,27⟩,⟨19,24⟩,[⟨.backward,⟨43,54⟩⟩,⟨.backward,⟨86,108⟩⟩,⟨.backward,⟨172,216⟩⟩,⟨.backward,⟨344,432⟩⟩,⟨.drop ⟨12,16⟩,⟨38,48⟩⟩,⟨.forward,⟨19,24⟩⟩]⟩,
  ⟨⟨7,32⟩,⟨2,9⟩,[⟨.forward,⟨35,144⟩⟩,⟨.forward,⟨53,216⟩⟩,⟨.forward,⟨80,324⟩⟩,⟨.forward,⟨40,162⟩⟩,⟨.forward,⟨20,81⟩⟩,⟨.drop ⟨0,3⟩,⟨2,9⟩⟩]⟩,
  ⟨⟨23,32⟩,⟨20,27⟩,[⟨.forward,⟨107,144⟩⟩,⟨.forward,⟨161,216⟩⟩,⟨.forward,⟨242,324⟩⟩,⟨.forward,⟨121,162⟩⟩,⟨.forward,⟨182,243⟩⟩,⟨.drop ⟨6,9⟩,⟨20,27⟩⟩]⟩,
  ⟨⟨15,64⟩,⟨20,81⟩,[⟨.forward,⟨71,288⟩⟩,⟨.forward,⟨107,432⟩⟩,⟨.forward,⟨161,648⟩⟩,⟨.forward,⟨242,972⟩⟩,⟨.forward,⟨121,486⟩⟩,⟨.forward,⟨182,729⟩⟩,⟨.drop ⟨6,27⟩,⟨20,81⟩⟩]⟩,
  ⟨⟨47,64⟩,⟨20,27⟩,[⟨.forward,⟨215,288⟩⟩,⟨.forward,⟨323,432⟩⟩,⟨.forward,⟨485,648⟩⟩,⟨.forward,⟨728,972⟩⟩,⟨.forward,⟨364,486⟩⟩,⟨.forward,⟨182,243⟩⟩,⟨.drop ⟨6,9⟩,⟨20,27⟩⟩]⟩,
  ⟨⟨1728,1728⟩,⟨2593,2592⟩,[⟨.forward,⟨2593,2592⟩⟩]⟩
]
theorem ok : rows.all validExtra=true := by decide +kernel
def covered (j : Nat) : Bool := rows.any (fits j)
theorem exclude (j : Nat) (hc : covered j=true) : ¬LMin (9*j+6) true := by
  obtain ⟨s,hm,H⟩:=List.any_eq_true.mp hc
  simp only [fits,decide_eq_true_eq] at H
  let t:=(j-s.j.a)/s.j.d
  have E := Nat.mod_add_div (j-s.j.a) s.j.d
  rw [H.2.2,Nat.zero_add] at E
  have J : s.j.at t=j := by unfold Prog.at t; omega
  have X := excludeExtra s (List.all_eq_true.mp ok s hm) t
  rwa [J] at X
end ShadowOrientedLexTiedExtraRows
