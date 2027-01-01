import ShadowBurdaDyadicMod1ReturnV2
namespace ShadowBurdaDyadicMod1Mask
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaGenericCheck
set_option maxHeartbeats 5000000
def residues : List Nat := [187,210,260,365,373,377,389,399,443,477,513,521,562,566,641,645,665,727,951,967,968,1096,1120,1134,1136,1199,1284,1330,1337,1389,1423,1432,1435,1477,1586,1590,1689,1705,1878,1960,1991,1992,2006,2030,2081,2111,2125,2158,2160,2241,2342,2361,2388,2501,2534,2536,2567,2743,2789,2816,2902,2919,2940,3053,3072,3105,3135,3215,3221,3259,3292,3399,3412,3449,3461,3477,3598,3758,3780,3799,3813,3904,4023,4030,4060,4168,4219,4271,4283,4286,4306,4316,4356,4423,4461,4466,4469,4485,4495,4507,4609,4622,4631,4658,4662,4724,4737,4761,4777,4823,4928,5064,5072,5073,5078,5103,5192,5216,5295,5330,5531,5573,5601,5633,5801,5888,5974,5991,6087,6102,6125,6126,6177,6207,6240,6254,6256,6293,6457,6484,6630,6632,6713,6792,6885,6912,6957,7015,7036,7102,7118,7149,7150,7253,7283,7317,7388,7398,7495,7541,7545,7654,7656,7694,7702,7809,8000,8060,8119,8126]
def ok (v : Nat) : Bool :=
  ShadowBurdaGroup1Minus2.pairs.any (fun f => decide ((3*v+1)%f.root.d=f.root.a)) &&
  ShadowBurdaAdjacentEvenV2.rows.all (fun f => decide ((4*v+1)%f.root.d≠f.root.a))
theorem allOK : residues.all (fun v => decide (v<8192) && ok v)=true := by decide +kernel
theorem count : residues.length=170 := by decide +kernel
theorem dims1 : ShadowBurdaAdjacentEvenV2.rows.all (fun f => decide (f.root.d∣8192 ∧ f.root.a<f.root.d))=true := by decide +kernel
theorem dims2 : ShadowBurdaGroup1Minus2.pairs.all (fun f => decide (f.root.d∣8192 ∧ f.root.a<f.root.d))=true := by decide +kernel
private theorem shiftMod (v c a m : Nat) (D : m∣8192) :
    (c*v+a)%m=(c*(v%8192)+a)%m := by
  obtain ⟨d,J⟩ := D
  have E := Nat.mod_add_div v 8192
  have H : c*v+a=(c*(v%8192)+a)+m*(c*d*(v/8192)) := by
    calc
      c*v+a=c*(v%8192+8192*(v/8192))+a := congrArg (fun x : Nat=>c*x+a) E.symm
      _=_ := by rw [J,Nat.mul_add]; ac_rfl
  rw [H,Nat.add_mul_mod_self_left]
theorem sound (v : Nat) (g : v%8192∈residues) :
    (∃ f : PairRow, f∈ShadowBurdaGroup1Minus2.pairs ∧ ∃ s : Nat, 3*v+1=f.root.at s) ∧
    ∀ f : ShadowBurdaGroup1Minus1.PairRow, f∈ShadowBurdaAdjacentEvenV2.rows → ∀ s : Nat, 4*v+1≠f.root.at s := by
  have H := List.all_eq_true.mp allOK (v%8192) g
  simp only [ok,Bool.and_eq_true] at H
  obtain ⟨_,A,B⟩ := H
  obtain ⟨f,fm,F⟩ := List.any_eq_true.mp A
  have D := of_decide_eq_true (List.all_eq_true.mp dims2 f fm)
  have V : (3*v+1)%f.root.d=f.root.a := (shiftMod v 3 1 f.root.d D.1).trans (of_decide_eq_true F)
  refine ⟨⟨f,fm,(3*v+1)/f.root.d,affineOfMod f.root _ V⟩,?_⟩
  intro r rm s E
  have R := of_decide_eq_true (List.all_eq_true.mp dims1 r rm)
  have N := of_decide_eq_true (List.all_eq_true.mp B r rm)
  have Q : (4*v+1)%r.root.d=r.root.a := by rw [E]; unfold Prog.at; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt R.2]
  exact N ((shiftMod v 4 1 r.root.d R.1).symm.trans Q)
end ShadowBurdaDyadicMod1Mask
