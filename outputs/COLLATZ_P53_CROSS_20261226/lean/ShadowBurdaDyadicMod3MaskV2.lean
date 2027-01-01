import ShadowBurdaDyadicMod3Return
namespace ShadowBurdaDyadicMod3MaskV2
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaGenericCheck
set_option maxHeartbeats 5000000
def residues : List Nat := [46,64,74,93,179,182,186,188,194,199,219,221,226,238,256,259,260,320,322,330,332,363,438,455,475,483,528,569,596,599,619,668,694,711,717,738,780,844,852,855,861,924,931,956,962,994,995,1040,1055,1062,1088,1120,1180,1203,1243,1250,1283,1284,1307,1354,1371,1394,1459,1462,1479,1488,1526,1543,1552,1567,1607,1610,1620,1629,1692,1699,1724,1730,1738,1776,1885,1899,1906,1948,1955,1960,1980,1986,2011,2015,2018,2086,2109,2112,2135,2141,2162,2211,2227,2230,2234,2242,2247,2253,2267,2304,2315,2368,2378,2380,2388,2411,2486,2503,2536,2551,2644,2647,2765,2786,2800,2816,2900,2909,2972,2979,2995,3004,3010,3042,3043,3062,3072,3088,3103,3135,3136,3146,3228,3251,3260,3277,3291,3293,3356,3394,3402,3412,3442,3478,3507,3510,3527,3574,3626,3641,3658,3668,3747,3766,3770,3772,3780,3823,3833,3904,3933,3996,4003,4019,4028,4034,4059,4066,4086,4160,4189,4275,4278,4282,4284,4290,4295,4315,4317,4334,4352,4356,4416,4418,4426,4428,4441,4459,4502,4534,4551,4571,4579,4639,4692,4695,4724,4764,4790,4794,4807,4810,4813,4834,4893,4928,4940,4948,4957,4978,4994,5020,5027,5052,5058,5069,5090,5091,5136,5151,5158,5181,5184,5196,5216,5276,5283,5299,5331,5339,5346,5350,5379,5450,5467,5490,5555,5558,5575,5603,5622,5648,5663,5703,5706,5716,5725,5795,5820,5826,5834,5878,5888,5904,5938,5958,5981,5995,6002,6013,6044,6051,6076,6082,6107,6114,6205,6208,6231,6237,6240,6307,6323,6326,6330,6338,6343,6349,6363,6400,6410,6411,6428,6464,6474,6476,6484,6491,6507,6582,6586,6599,6632,6647,6698,6727,6740,6743,6749,6850,6861,6882,6896,6912,6996,7005,7019,7068,7075,7091,7100,7106,7138,7139,7158,7184,7199,7232,7242,7255,7324,7339,7347,7387,7395,7406,7435,7452,7498,7530,7538,7574,7575,7603,7606,7623,7643,7656,7670,7671,7722,7737,7754,7764,7766,7843,7866,7868,7879,8000,8012,8028,8029,8092,8099,8124,8130,8155,8162]
def ok (v : Nat) : Bool :=
  ShadowBurdaGroup1Minus4.pairs.any (fun f => decide ((9*v+6)%f.root.d=f.root.a)) &&
  ShadowBurdaAdjacentEvenV2.rows.all (fun f => decide ((16*v+11)%f.root.d≠f.root.a))
theorem allOK : residues.all (fun v => decide (v<8192) && ok v)=true := by decide +kernel
theorem count : residues.length=365 := by decide +kernel
theorem dims1 : ShadowBurdaAdjacentEvenV2.rows.all (fun f => decide (f.root.d∣8192 ∧ f.root.a<f.root.d))=true := by decide +kernel
theorem dims4 : ShadowBurdaGroup1Minus4.pairs.all (fun f => decide (f.root.d∣8192 ∧ f.root.a<f.root.d))=true := by decide +kernel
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
    (∃ f : ShadowBurdaGroup1Minus4.PairRow, f∈ShadowBurdaGroup1Minus4.pairs ∧ ∃ s : Nat, 9*v+6=f.root.at s) ∧
    ∀ f : ShadowBurdaGroup1Minus1.PairRow, f∈ShadowBurdaAdjacentEvenV2.rows → ∀ s : Nat, 16*v+11≠f.root.at s := by
  have H := List.all_eq_true.mp allOK (v%8192) g
  simp only [ok,Bool.and_eq_true] at H
  obtain ⟨_,A,B⟩ := H
  obtain ⟨f,fm,F⟩ := List.any_eq_true.mp A
  have D := of_decide_eq_true (List.all_eq_true.mp dims4 f fm)
  have V : (9*v+6)%f.root.d=f.root.a := (shiftMod v 9 6 f.root.d D.1).trans (of_decide_eq_true F)
  refine ⟨⟨f,fm,(9*v+6)/f.root.d,affineOfMod f.root _ V⟩,?_⟩
  intro r rm s E
  have R := of_decide_eq_true (List.all_eq_true.mp dims1 r rm)
  have N := of_decide_eq_true (List.all_eq_true.mp B r rm)
  have Q : (16*v+11)%r.root.d=r.root.a := by rw [E]; unfold Prog.at; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt R.2]
  exact N ((shiftMod v 16 11 r.root.d R.1).symm.trans Q)
end ShadowBurdaDyadicMod3MaskV2
