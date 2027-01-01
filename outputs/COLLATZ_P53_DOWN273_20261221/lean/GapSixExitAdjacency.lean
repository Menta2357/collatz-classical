import GapSixAllWords
namespace GapSixExitAdjacency
open Phase85Unweighted
open TerrasClock (orbit)
theorem normalize (t : Nat) :
    orbit (4+16*t) 4=1+3*t ∧ orbit (10+16*t) 4=2+3*t :=
  ⟨meet_sound ⟨4,16⟩ 4 ⟨1,3⟩ 0 (by decide +kernel) t,
   meet_sound ⟨10,16⟩ 4 ⟨2,3⟩ 0 (by decide +kernel) t⟩

theorem exit26 (t : Nat) : orbit (20+128*t) 7=orbit (26+128*t) 7 :=
  meet_sound ⟨20,128⟩ 7 ⟨26,128⟩ 7 (by decide +kernel) t
#print axioms exit26

theorem exit186 (t : Nat) : orbit (180+256*t) 8=orbit (186+256*t) 8 :=
  meet_sound ⟨180,256⟩ 8 ⟨186,256⟩ 8 (by decide +kernel) t
#print axioms exit186

theorem exit202 (t : Nat) : orbit (196+512*t) 9=orbit (202+512*t) 9 :=
  meet_sound ⟨196,512⟩ 9 ⟨202,512⟩ 9 (by decide +kernel) t
#print axioms exit202

theorem exit122 (t : Nat) : orbit (116+512*t) 9=orbit (122+512*t) 9 :=
  meet_sound ⟨116,512⟩ 9 ⟨122,512⟩ 9 (by decide +kernel) t
#print axioms exit122

theorem exit762 (t : Nat) : orbit (756+1024*t) 10=orbit (762+1024*t) 10 :=
  meet_sound ⟨756,1024⟩ 10 ⟨762,1024⟩ 10 (by decide +kernel) t
#print axioms exit762

theorem exit586 (t : Nat) : orbit (580+1024*t) 10=orbit (586+1024*t) 10 :=
  meet_sound ⟨580,1024⟩ 10 ⟨586,1024⟩ 10 (by decide +kernel) t
#print axioms exit586

theorem exit842 (t : Nat) : orbit (836+2048*t) 11=orbit (842+2048*t) 11 :=
  meet_sound ⟨836,2048⟩ 11 ⟨842,2048⟩ 11 (by decide +kernel) t
#print axioms exit842

theorem exit266 (t : Nat) : orbit (260+2048*t) 11=orbit (266+2048*t) 11 :=
  meet_sound ⟨260,2048⟩ 11 ⟨266,2048⟩ 11 (by decide +kernel) t
#print axioms exit266

theorem exit506 (t : Nat) : orbit (500+2048*t) 11=orbit (506+2048*t) 11 :=
  meet_sound ⟨500,2048⟩ 11 ⟨506,2048⟩ 11 (by decide +kernel) t
#print axioms exit506

#print axioms normalize
end GapSixExitAdjacency
