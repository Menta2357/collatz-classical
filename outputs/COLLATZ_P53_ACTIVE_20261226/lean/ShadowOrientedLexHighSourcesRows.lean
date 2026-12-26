import ShadowOrientedLexHighSourcesV2
namespace ShadowOrientedLexHighSourcesRows
open ShadowOrientedLexHighSourcesV2 ShadowOrientedRegionLexMinimum
open Phase85Unweighted
set_option maxHeartbeats 1500000
def rows : List Row := [
  ⟨⟨3,4⟩,36,⟨1093,1458⟩,[⟨.forward,⟨431,576⟩⟩,⟨.forward,⟨647,864⟩⟩,⟨.forward,⟨971,1296⟩⟩,⟨.forward,⟨1457,1944⟩⟩,⟨.forward,⟨2186,2916⟩⟩,⟨.forward,⟨1093,1458⟩⟩],[⟨.forward,⟨161,216⟩⟩,⟨.forward,⟨242,324⟩⟩,⟨.forward,⟨121,162⟩⟩,⟨.forward,⟨182,243⟩⟩,⟨.lift ⟨60,81⟩,⟨1640,2187⟩⟩,⟨.backward,⟨1093,1458⟩⟩]⟩,
  ⟨⟨1,4⟩,27,⟨323,1296⟩,[⟨.forward,⟨143,576⟩⟩,⟨.forward,⟨215,864⟩⟩,⟨.forward,⟨323,1296⟩⟩],[⟨.forward,⟨13,54⟩⟩,⟨.forward,⟨20,81⟩⟩,⟨.lift ⟨6,27⟩,⟨182,729⟩⟩,⟨.backward,⟨364,1458⟩⟩,⟨.backward,⟨728,2916⟩⟩,⟨.backward,⟨485,1944⟩⟩,⟨.backward,⟨323,1296⟩⟩]⟩,
  ⟨⟨6,8⟩,27,⟨4373,5832⟩,[⟨.forward,⟨863,1152⟩⟩,⟨.forward,⟨1295,1728⟩⟩,⟨.forward,⟨1943,2592⟩⟩,⟨.forward,⟨2915,3888⟩⟩,⟨.forward,⟨4373,5832⟩⟩],[⟨.forward,⟨242,324⟩⟩,⟨.forward,⟨121,162⟩⟩,⟨.forward,⟨182,243⟩⟩,⟨.lift ⟨60,81⟩,⟨1640,2187⟩⟩,⟨.backward,⟨3280,4374⟩⟩,⟨.backward,⟨6560,8748⟩⟩,⟨.backward,⟨4373,5832⟩⟩]⟩,
  ⟨⟨2,3⟩,48,⟨127,192⟩,[⟨.backward,⟨127,192⟩⟩],[⟨.forward,⟨143,216⟩⟩,⟨.backward,⟨286,432⟩⟩,⟨.backward,⟨572,864⟩⟩,⟨.backward,⟨1144,1728⟩⟩,⟨.backward,⟨2288,3456⟩⟩,⟨.drop ⟨84,128⟩,⟨254,384⟩⟩,⟨.forward,⟨127,192⟩⟩]⟩
]
theorem ok : rows.all valid=true := by decide +kernel
theorem excludeRow (s : Row) (hm : s∈rows) (t : Nat) :
    ¬LMin (9*(32*s.w.at t-1)+6) true :=
  ShadowOrientedLexHighSourcesV2.excludeRow s (List.all_eq_true.mp ok s hm) t

def fits (w : Nat) (s : Row) : Bool := decide (0<s.w.d ∧ s.w.a≤w ∧ (w-s.w.a)%s.w.d=0)
def covered (w : Nat) : Bool := rows.any (fits w)
theorem exclude (w : Nat) (hc : covered w=true) : ¬LMin (9*(32*w-1)+6) true := by
  obtain ⟨s,hm,H⟩:=List.any_eq_true.mp hc
  simp only [fits,decide_eq_true_eq] at H
  let t:=(w-s.w.a)/s.w.d
  have E := Nat.mod_add_div (w-s.w.a) s.w.d
  rw [H.2.2,Nat.zero_add] at E
  have J : s.w.at t=w := by unfold Prog.at t; omega
  have X := excludeRow s hm t
  rwa [J] at X
end ShadowOrientedLexHighSourcesRows
