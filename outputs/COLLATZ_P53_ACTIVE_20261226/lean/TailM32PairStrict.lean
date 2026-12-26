import Tail521Strict
namespace TailM32Strict
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Balance (NewDown newRank weights522)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem row3 (t : Nat) (ih : ∀ j, NewDown (3+192*t) j → Transfer j) : Transfer (3+192*t) := by
  intro hx
  have x0 := (P53Three.meeting (P53M32.row3P00 t) (P53M32.row3P01 t)).mp hx
  have y0 := ih (7+384*t) (AutoRank.sound weights522 ⟨3,192,7,384⟩ (by decide +kernel) t) x0
  have x1 := (P53Three.meeting (P53M32.row3P02 t) (P53M32.row3P03 t)).mp y0
  have y1 := ih (61+3072*t) (AutoRank.sound weights522 ⟨3,192,61,3072⟩ (by decide +kernel) t) x1
  exact (P53Three.meeting (P53M32.row3P04 t) (P53M32.row3P05 t)).mp y1

theorem row67 (t : Nat) (ih : ∀ j, NewDown (67+576*t) j → Transfer j) : Transfer (67+576*t) := by
  intro hx
  have x0 := (P53Three.meeting (P53M32.row67P00 t) (P53M32.row67P01 t)).mp hx
  have y0 := ih (92689+786432*t) (AutoRank.sound weights522 ⟨67,576,92689,786432⟩ (by decide +kernel) t) x0
  have x1 := (P53Three.meeting (P53M32.row67P02 t) (P53M32.row67P03 t)).mp y0
  have y1 := ih (104275+884736*t) (AutoRank.sound weights522 ⟨67,576,104275,884736⟩ (by decide +kernel) t) x1
  have x2 := (P53Three.meeting (P53M32.row67P04 t) (P53M32.row67P05 t)).mp y1
  have y2 := ih (4887+41472*t) (AutoRank.sound weights522 ⟨67,576,4887,41472⟩ (by decide +kernel) t) x2
  have x3 := (P53Three.meeting (P53M32.row67P06 t) (P53M32.row67P07 t)).mp y2
  have y3 := ih (26067+221184*t) (AutoRank.sound weights522 ⟨67,576,26067,221184⟩ (by decide +kernel) t) x3
  have x4 := (P53Three.meeting (P53M32.row67P08 t) (P53M32.row67P09 t)).mp y3
  have y4 := ih (1447+12288*t) (AutoRank.sound weights522 ⟨67,576,1447,12288⟩ (by decide +kernel) t) x4
  have x5 := (P53Three.meeting (P53M32.row67P10 t) (P53M32.row67P11 t)).mp y4
  have y5 := ih (11581+98304*t) (AutoRank.sound weights522 ⟨67,576,11581,98304⟩ (by decide +kernel) t) x5
  exact (P53Three.meeting (P53M32.row67P12 t) (P53M32.row67P13 t)).mp y5

theorem row259 (t : Nat) (ih : ∀ j, NewDown (259+576*t) j → Transfer j) : Transfer (259+576*t) := by
  intro hx
  have x0 := (P53Three.meeting (P53M32.row259P00 t) (P53M32.row259P01 t)).mp hx
  have y0 := ih (519+1152*t) (AutoRank.sound weights522 ⟨259,576,519,1152⟩ (by decide +kernel) t) x0
  have x1 := (P53Three.meeting (P53M32.row259P02 t) (P53M32.row259P03 t)).mp y0
  have y1 := ih (9355+20736*t) (AutoRank.sound weights522 ⟨259,576,9355,20736⟩ (by decide +kernel) t) x1
  have x2 := (P53Three.meeting (P53M32.row259P04 t) (P53M32.row259P05 t)).mp y1
  have y2 := ih (7185241+15925248*t) (AutoRank.sound weights522 ⟨259,576,7185241,15925248⟩ (by decide +kernel) t) x2
  have x3 := (P53Three.meeting (P53M32.row259P06 t) (P53M32.row259P07 t)).mp y2
  have y3 := ih (168403+373248*t) (AutoRank.sound weights522 ⟨259,576,168403,373248⟩ (by decide +kernel) t) x3
  have x4 := (P53Three.meeting (P53M32.row259P08 t) (P53M32.row259P09 t)).mp y3
  have y4 := ih (88699+196608*t) (AutoRank.sound weights522 ⟨259,576,88699,196608⟩ (by decide +kernel) t) x4
  have x5 := (P53Three.meeting (P53M32.row259P10 t) (P53M32.row259P11 t)).mp y4
  have y5 := ih (1419193+3145728*t) (AutoRank.sound weights522 ⟨259,576,1419193,3145728⟩ (by decide +kernel) t) x5
  exact (P53Three.meeting (P53M32.row259P12 t) (P53M32.row259P13 t)).mp y5

theorem row99 (t : Nat) (ih : ∀ j, NewDown (99+576*t) j → Transfer j) : Transfer (99+576*t) := by
  intro hx
  have x0 := (P53Three.meeting (P53M32.row99P00 t) (P53M32.row99P01 t)).mp hx
  have y0 := ih (51121+294912*t) (AutoRank.sound weights522 ⟨99,576,51121,294912⟩ (by decide +kernel) t) x0
  have x1 := (P53Three.meeting (P53M32.row99P02 t) (P53M32.row99P03 t)).mp y0
  have y1 := ih (460095+2654208*t) (AutoRank.sound weights522 ⟨99,576,460095,2654208⟩ (by decide +kernel) t) x1
  have x2 := (P53Three.meeting (P53M32.row99P04 t) (P53M32.row99P05 t)).mp y1
  have y2 := ih (817945+4718592*t) (AutoRank.sound weights522 ⟨99,576,817945,4718592⟩ (by decide +kernel) t) x2
  have x3 := (P53Three.meeting (P53M32.row99P06 t) (P53M32.row99P07 t)).mp y2
  have y3 := ih (655095+3779136*t) (AutoRank.sound weights522 ⟨99,576,655095,3779136⟩ (by decide +kernel) t) x3
  have x4 := (P53Three.meeting (P53M32.row99P08 t) (P53M32.row99P09 t)).mp y3
  have y4 := ih (1635891+9437184*t) (AutoRank.sound weights522 ⟨99,576,1635891,9437184⟩ (by decide +kernel) t) x4
  have x5 := (P53Three.meeting (P53M32.row99P10 t) (P53M32.row99P11 t)).mp y4
  have y5 := ih (6211321+35831808*t) (AutoRank.sound weights522 ⟨99,576,6211321,35831808⟩ (by decide +kernel) t) x5
  have x6 := (P53Three.meeting (P53M32.row99P12 t) (P53M32.row99P13 t)).mp y5
  have y6 := ih (1035219+5971968*t) (AutoRank.sound weights522 ⟨99,576,1035219,5971968⟩ (by decide +kernel) t) x6
  have x7 := (P53Three.meeting (P53M32.row99P14 t) (P53M32.row99P15 t)).mp y6
  have y7 := ih (28755+165888*t) (AutoRank.sound weights522 ⟨99,576,28755,165888⟩ (by decide +kernel) t) x7
  have x8 := (P53Three.meeting (P53M32.row99P16 t) (P53M32.row99P17 t)).mp y7
  have y8 := ih (17035+98304*t) (AutoRank.sound weights522 ⟨99,576,17035,98304⟩ (by decide +kernel) t) x8
  have x9 := (P53Three.meeting (P53M32.row99P18 t) (P53M32.row99P19 t)).mp y8
  have y9 := ih (57495+331776*t) (AutoRank.sound weights522 ⟨99,576,57495,331776⟩ (by decide +kernel) t) x9
  have x10 := (P53Three.meeting (P53M32.row99P20 t) (P53M32.row99P21 t)).mp y9
  have y10 := ih (306643+1769472*t) (AutoRank.sound weights522 ⟨99,576,306643,1769472⟩ (by decide +kernel) t) x10
  exact (P53Three.meeting (P53M32.row99P22 t) (P53M32.row99P23 t)).mp y10

theorem row163 (t : Nat) (ih : ∀ j, NewDown (163+576*t) j → Transfer j) : Transfer (163+576*t) := by
  intro hx
  have x0 := (P53Three.meeting (P53M32.row163P00 t) (P53M32.row163P01 t)).mp hx
  have y0 := ih (13981+49152*t) (AutoRank.sound weights522 ⟨163,576,13981,49152⟩ (by decide +kernel) t) x0
  have x1 := (P53Three.meeting (P53M32.row163P02 t) (P53M32.row163P03 t)).mp y0
  have y1 := ih (566257+1990656*t) (AutoRank.sound weights522 ⟨163,576,566257,1990656⟩ (by decide +kernel) t) x1
  have x2 := (P53Three.meeting (P53M32.row163P04 t) (P53M32.row163P05 t)).mp y1
  have y2 := ih (9060123+31850496*t) (AutoRank.sound weights522 ⟨163,576,9060123,31850496⟩ (by decide +kernel) t) x2
  have x3 := (P53Three.meeting (P53M32.row163P06 t) (P53M32.row163P07 t)).mp y2
  have y3 := ih (1274079+4478976*t) (AutoRank.sound weights522 ⟨163,576,1274079,4478976⟩ (by decide +kernel) t) x3
  have x4 := (P53Three.meeting (P53M32.row163P08 t) (P53M32.row163P09 t)).mp y3
  have y4 := ih (6795091+23887872*t) (AutoRank.sound weights522 ⟨163,576,6795091,23887872⟩ (by decide +kernel) t) x4
  have x5 := (P53Three.meeting (P53M32.row163P10 t) (P53M32.row163P11 t)).mp y4
  have y5 := ih (318519+1119744*t) (AutoRank.sound weights522 ⟨163,576,318519,1119744⟩ (by decide +kernel) t) x5
  have x6 := (P53Three.meeting (P53M32.row163P12 t) (P53M32.row163P13 t)).mp y5
  have y6 := ih (1698771+5971968*t) (AutoRank.sound weights522 ⟨163,576,1698771,5971968⟩ (by decide +kernel) t) x6
  have x7 := (P53Three.meeting (P53M32.row163P14 t) (P53M32.row163P15 t)).mp y6
  have y7 := ih (47187+165888*t) (AutoRank.sound weights522 ⟨163,576,47187,165888⟩ (by decide +kernel) t) x7
  have x8 := (P53Three.meeting (P53M32.row163P16 t) (P53M32.row163P17 t)).mp y7
  have y8 := ih (41937+147456*t) (AutoRank.sound weights522 ⟨163,576,41937,147456⟩ (by decide +kernel) t) x8
  have x9 := (P53Three.meeting (P53M32.row163P18 t) (P53M32.row163P19 t)).mp y8
  have y9 := ih (1132317+3981312*t) (AutoRank.sound weights522 ⟨163,576,1132317,3981312⟩ (by decide +kernel) t) x9
  have x10 := (P53Three.meeting (P53M32.row163P20 t) (P53M32.row163P21 t)).mp y9
  have y10 := ih (503251+1769472*t) (AutoRank.sound weights522 ⟨163,576,503251,1769472⟩ (by decide +kernel) t) x10
  exact (P53Three.meeting (P53M32.row163P22 t) (P53M32.row163P23 t)).mp y10

theorem row291 (t : Nat) (ih : ∀ j, NewDown (291+576*t) j → Transfer j) : Transfer (291+576*t) := by
  intro hx
  have x0 := (P53Three.meeting (P53M32.row291P00 t) (P53M32.row291P01 t)).mp hx
  have y0 := ih (28017+55296*t) (AutoRank.sound weights522 ⟨291,576,28017,55296⟩ (by decide +kernel) t) x0
  have x1 := (P53Three.meeting (P53M32.row291P02 t) (P53M32.row291P03 t)).mp y0
  have y1 := ih (398473+786432*t) (AutoRank.sound weights522 ⟨291,576,398473,786432⟩ (by decide +kernel) t) x1
  have x2 := (P53Three.meeting (P53M32.row291P04 t) (P53M32.row291P05 t)).mp y1
  have y2 := ih (796939+1572864*t) (AutoRank.sound weights522 ⟨291,576,796939,1572864⟩ (by decide +kernel) t) x2
  have x3 := (P53Three.meeting (P53M32.row291P06 t) (P53M32.row291P07 t)).mp y2
  have y3 := ih (149413+294912*t) (AutoRank.sound weights522 ⟨291,576,149413,294912⟩ (by decide +kernel) t) x3
  have x4 := (P53Three.meeting (P53M32.row291P08 t) (P53M32.row291P09 t)).mp y3
  have y4 := ih (1792953+3538944*t) (AutoRank.sound weights522 ⟨291,576,1792953,3538944⟩ (by decide +kernel) t) x4
  have x5 := (P53Three.meeting (P53M32.row291P10 t) (P53M32.row291P11 t)).mp y4
  have y5 := ih (99607+196608*t) (AutoRank.sound weights522 ⟨291,576,99607,196608⟩ (by decide +kernel) t) x5
  have x6 := (P53Three.meeting (P53M32.row291P12 t) (P53M32.row291P13 t)).mp y5
  have y6 := ih (896469+1769472*t) (AutoRank.sound weights522 ⟨291,576,896469,1769472⟩ (by decide +kernel) t) x6
  have x7 := (P53Three.meeting (P53M32.row291P14 t) (P53M32.row291P15 t)).mp y6
  have y7 := ih (2017053+3981312*t) (AutoRank.sound weights522 ⟨291,576,2017053,3981312⟩ (by decide +kernel) t) x7
  have x8 := (P53Three.meeting (P53M32.row291P16 t) (P53M32.row291P17 t)).mp y7
  have y8 := ih (896467+1769472*t) (AutoRank.sound weights522 ⟨291,576,896467,1769472⟩ (by decide +kernel) t) x8
  exact (P53Three.meeting (P53M32.row291P18 t) (P53M32.row291P19 t)).mp y8

theorem row355 (t : Nat) (ih : ∀ j, NewDown (355+576*t) j → Transfer j) : Transfer (355+576*t) := by
  intro hx
  have x0 := (P53Three.meeting (P53M32.row355P00 t) (P53M32.row355P01 t)).mp hx
  have y0 := ih (1897+3072*t) (AutoRank.sound weights522 ⟨355,576,1897,3072⟩ (by decide +kernel) t) x0
  have x1 := (P53Three.meeting (P53M32.row355P02 t) (P53M32.row355P03 t)).mp y0
  have y1 := ih (15181+24576*t) (AutoRank.sound weights522 ⟨355,576,15181,24576⟩ (by decide +kernel) t) x1
  have x2 := (P53Three.meeting (P53M32.row355P04 t) (P53M32.row355P05 t)).mp y1
  have y2 := ih (409905+663552*t) (AutoRank.sound weights522 ⟨355,576,409905,663552⟩ (by decide +kernel) t) x2
  have x3 := (P53Three.meeting (P53M32.row355P06 t) (P53M32.row355P07 t)).mp y2
  have y3 := ih (5829769+9437184*t) (AutoRank.sound weights522 ⟨355,576,5829769,9437184⟩ (by decide +kernel) t) x3
  have x4 := (P53Three.meeting (P53M32.row355P08 t) (P53M32.row355P09 t)).mp y3
  have y4 := ih (2914873+4718592*t) (AutoRank.sound weights522 ⟨355,576,2914873,4718592⟩ (by decide +kernel) t) x4
  have x5 := (P53Three.meeting (P53M32.row355P10 t) (P53M32.row355P11 t)).mp y4
  have y5 := ih (2459421+3981312*t) (AutoRank.sound weights522 ⟨355,576,2459421,3981312⟩ (by decide +kernel) t) x5
  have x6 := (P53Three.meeting (P53M32.row355P12 t) (P53M32.row355P13 t)).mp y5
  have y6 := ih (1093075+1769472*t) (AutoRank.sound weights522 ⟨355,576,1093075,1769472⟩ (by decide +kernel) t) x6
  exact (P53Three.meeting (P53M32.row355P14 t) (P53M32.row355P15 t)).mp y6

theorem row483 (t : Nat) (ih : ∀ j, NewDown (483+576*t) j → Transfer j) : Transfer (483+576*t) := by
  intro hx
  have x0 := (P53Three.meeting (P53M32.row483P00 t) (P53M32.row483P01 t)).mp hx
  have y0 := ih (10321+12288*t) (AutoRank.sound weights522 ⟨483,576,10321,12288⟩ (by decide +kernel) t) x0
  have x1 := (P53Three.meeting (P53M32.row483P02 t) (P53M32.row483P03 t)).mp y0
  have y1 := ih (185791+221184*t) (AutoRank.sound weights522 ⟨483,576,185791,221184⟩ (by decide +kernel) t) x1
  have x2 := (P53Three.meeting (P53M32.row483P04 t) (P53M32.row483P05 t)).mp y1
  have y2 := ih (2972667+3538944*t) (AutoRank.sound weights522 ⟨483,576,2972667,3538944⟩ (by decide +kernel) t) x2
  have x3 := (P53Three.meeting (P53M32.row483P06 t) (P53M32.row483P07 t)).mp y2
  have y3 := ih (23223+27648*t) (AutoRank.sound weights522 ⟨483,576,23223,27648⟩ (by decide +kernel) t) x3
  have x4 := (P53Three.meeting (P53M32.row483P08 t) (P53M32.row483P09 t)).mp y3
  have y4 := ih (123859+147456*t) (AutoRank.sound weights522 ⟨483,576,123859,147456⟩ (by decide +kernel) t) x4
  have x5 := (P53Three.meeting (P53M32.row483P10 t) (P53M32.row483P11 t)).mp y4
  have y5 := ih (247717+294912*t) (AutoRank.sound weights522 ⟨483,576,247717,294912⟩ (by decide +kernel) t) x5
  have x6 := (P53Three.meeting (P53M32.row483P12 t) (P53M32.row483P13 t)).mp y5
  have y6 := ih (1114725+1327104*t) (AutoRank.sound weights522 ⟨483,576,1114725,1327104⟩ (by decide +kernel) t) x6
  have x7 := (P53Three.meeting (P53M32.row483P14 t) (P53M32.row483P15 t)).mp y6
  have y7 := ih (5945203+7077888*t) (AutoRank.sound weights522 ⟨483,576,5945203,7077888⟩ (by decide +kernel) t) x7
  have x8 := (P53Three.meeting (P53M32.row483P16 t) (P53M32.row483P17 t)).mp y7
  have y8 := ih (1981725+2359296*t) (AutoRank.sound weights522 ⟨483,576,1981725,2359296⟩ (by decide +kernel) t) x8
  have x9 := (P53Three.meeting (P53M32.row483P18 t) (P53M32.row483P19 t)).mp y8
  have y9 := ih (1486293+1769472*t) (AutoRank.sound weights522 ⟨483,576,1486293,1769472⟩ (by decide +kernel) t) x9
  have x10 := (P53Three.meeting (P53M32.row483P20 t) (P53M32.row483P21 t)).mp y9
  have y10 := ih (3344157+3981312*t) (AutoRank.sound weights522 ⟨483,576,3344157,3981312⟩ (by decide +kernel) t) x10
  have x11 := (P53Three.meeting (P53M32.row483P22 t) (P53M32.row483P23 t)).mp y10
  have y11 := ih (1486291+1769472*t) (AutoRank.sound weights522 ⟨483,576,1486291,1769472⟩ (by decide +kernel) t) x11
  exact (P53Three.meeting (P53M32.row483P24 t) (P53M32.row483P25 t)).mp y11

theorem row547 (t : Nat) (ih : ∀ j, NewDown (547+576*t) j → Transfer j) : Transfer (547+576*t) := by
  intro hx
  have x0 := (P53Three.meeting (P53M32.row547P00 t) (P53M32.row547P01 t)).mp hx
  have y0 := ih (93499+98304*t) (AutoRank.sound weights522 ⟨547,576,93499,98304⟩ (by decide +kernel) t) x0
  have x1 := (P53Three.meeting (P53M32.row547P02 t) (P53M32.row547P03 t)).mp y0
  have y1 := ih (4487995+4718592*t) (AutoRank.sound weights522 ⟨547,576,4487995,4718592⟩ (by decide +kernel) t) x1
  have x2 := (P53Three.meeting (P53M32.row547P04 t) (P53M32.row547P05 t)).mp y1
  have y2 := ih (631123+663552*t) (AutoRank.sound weights522 ⟨547,576,631123,663552⟩ (by decide +kernel) t) x2
  have x3 := (P53Three.meeting (P53M32.row547P06 t) (P53M32.row547P07 t)).mp y2
  have y3 := ih (70123+73728*t) (AutoRank.sound weights522 ⟨547,576,70123,73728⟩ (by decide +kernel) t) x3
  have x4 := (P53Three.meeting (P53M32.row547P08 t) (P53M32.row547P09 t)).mp y3
  have y4 := ih (420741+442368*t) (AutoRank.sound weights522 ⟨547,576,420741,442368⟩ (by decide +kernel) t) x4
  have x5 := (P53Three.meeting (P53M32.row547P10 t) (P53M32.row547P11 t)).mp y4
  have y5 := ih (2243955+2359296*t) (AutoRank.sound weights522 ⟨547,576,2243955,2359296⟩ (by decide +kernel) t) x5
  have x6 := (P53Three.meeting (P53M32.row547P12 t) (P53M32.row547P13 t)).mp y5
  have y6 := ih (140241+147456*t) (AutoRank.sound weights522 ⟨547,576,140241,147456⟩ (by decide +kernel) t) x6
  have x7 := (P53Three.meeting (P53M32.row547P14 t) (P53M32.row547P15 t)).mp y6
  have y7 := ih (3786525+3981312*t) (AutoRank.sound weights522 ⟨547,576,3786525,3981312⟩ (by decide +kernel) t) x7
  have x8 := (P53Three.meeting (P53M32.row547P16 t) (P53M32.row547P17 t)).mp y7
  have y8 := ih (1682899+1769472*t) (AutoRank.sound weights522 ⟨547,576,1682899,1769472⟩ (by decide +kernel) t) x8
  exact (P53Three.meeting (P53M32.row547P18 t) (P53M32.row547P19 t)).mp y8

private theorem cover (i : Nat) (phase : i%32=3) (tern : i%3≠2) :
    i%192=3 ∨ i%576=67 ∨ i%576=259 ∨ i%576=451 ∨ i%576=99 ∨
    i%576=163 ∨ i%576=291 ∨ i%576=355 ∨ i%576=483 ∨ i%576=547 := by
  have residues : ∀ x : Fin 576, x.val%32=3 → x.val%3≠2 →
      x.val%192=3 ∨ x.val=67 ∨ x.val=259 ∨ x.val=451 ∨ x.val=99 ∨
      x.val=163 ∨ x.val=291 ∨ x.val=355 ∨ x.val=483 ∨ x.val=547 := by
    decide +kernel
  have h := residues ⟨i%576, Nat.mod_lt _ (by decide)⟩
  change (i%576)%32=3 → (i%576)%3≠2 →
    (i%576)%192=3 ∨ i%576=67 ∨ i%576=259 ∨ i%576=451 ∨ i%576=99 ∨
    i%576=163 ∨ i%576=291 ∨ i%576=355 ∨ i%576=483 ∨ i%576=547 at h
  rw [Nat.mod_mod_of_dvd i (show 32 ∣ 576 by decide),
      Nat.mod_mod_of_dvd i (show 3 ∣ 576 by decide),
      Nat.mod_mod_of_dvd i (show 192 ∣ 576 by decide)] at h
  exact h phase tern

theorem family (i : Nat) (phase : i%32=3) (tern : i%3≠2) (ih : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  rcases cover i phase tern with h|h|h|h|h|h|h|h|h|h
  · have eq : i = 3+192*(i/192) := by omega
    rw [eq] at ih ⊢
    exact row3 _ ih
  · have eq : i = 67+576*(i/576) := by omega
    rw [eq] at ih ⊢
    exact row67 _ ih
  · have eq : i = 259+576*(i/576) := by omega
    rw [eq] at ih ⊢
    exact row259 _ ih
  · have eq : i = 451+576*(i/576) := by omega
    rw [eq] at ih ⊢
    exact Tail521Strict.repair451 _ ih
  · have eq : i = 99+576*(i/576) := by omega
    rw [eq] at ih ⊢
    exact row99 _ ih
  · have eq : i = 163+576*(i/576) := by omega
    rw [eq] at ih ⊢
    exact row163 _ ih
  · have eq : i = 291+576*(i/576) := by omega
    rw [eq] at ih ⊢
    exact row291 _ ih
  · have eq : i = 355+576*(i/576) := by omega
    rw [eq] at ih ⊢
    exact row355 _ ih
  · have eq : i = 483+576*(i/576) := by omega
    rw [eq] at ih ⊢
    exact row483 _ ih
  · have eq : i = 547+576*(i/576) := by omega
    rw [eq] at ih ⊢
    exact row547 _ ih

#print axioms family
end TailM32Strict
namespace TailPairStrict
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Balance (NewDown newRank weights522)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem row1mod3 (t : Nat) (ih : ∀ j, NewDown (3123+6144*t) j → Transfer j) :
    Transfer (3123+6144*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row1mod3P00 t) (P53Pair.row1mod3P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row1mod3P02 t) (P53Pair.row1mod3P03 t)).mp
    ((ih (1349605+2654208*t) (AutoRank.sound weights522 ⟨3123,6144,1349605,2654208⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Pair.row1mod3P04 t) (P53Pair.row1mod3P05 t)).mp
    ((ih (168699+331776*t) (AutoRank.sound weights522 ⟨3123,6144,168699,331776⟩ (by decide +kernel) t)) step1)
  have step3 := (P53Three.meeting (P53Pair.row1mod3P06 t) (P53Pair.row1mod3P07 t)).mp
    ((ih (224929+442368*t) (AutoRank.sound weights522 ⟨3123,6144,224929,442368⟩ (by decide +kernel) t)) step2)
  exact (P53Three.meeting (P53Pair.row1mod3P08 t) (P53Pair.row1mod3P09 t)).mp
    ((ih (24991+49152*t) (AutoRank.sound weights522 ⟨3123,6144,24991,49152⟩ (by decide +kernel) t)) step3)

theorem row0mod9 (t : Nat) (ih : ∀ j, NewDown (1075+18432*t) j → Transfer j) :
    Transfer (1075+18432*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row0mod9P00 t) (P53Pair.row0mod9P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row0mod9P02 t) (P53Pair.row0mod9P03 t)).mp
    ((ih (137737+2359296*t) (AutoRank.sound weights522 ⟨1075,18432,137737,2359296⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Pair.row0mod9P04 t) (P53Pair.row0mod9P05 t)).mp
    ((ih (77473+1327104*t) (AutoRank.sound weights522 ⟨1075,18432,77473,1327104⟩ (by decide +kernel) t)) step1)
  exact (P53Three.meeting (P53Pair.row0mod9P06 t) (P53Pair.row0mod9P07 t)).mp
    ((ih (8607+147456*t) (AutoRank.sound weights522 ⟨1075,18432,8607,147456⟩ (by decide +kernel) t)) step2)

theorem row3mod9 (t : Nat) (ih : ∀ j, NewDown (7219+18432*t) j → Transfer j) :
    Transfer (7219+18432*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row3mod9P00 t) (P53Pair.row3mod9P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row3mod9P02 t) (P53Pair.row3mod9P03 t)).mp
    ((ih (924169+2359296*t) (AutoRank.sound weights522 ⟨7219,18432,924169,2359296⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Pair.row3mod9P04 t) (P53Pair.row3mod9P05 t)).mp
    ((ih (519841+1327104*t) (AutoRank.sound weights522 ⟨7219,18432,519841,1327104⟩ (by decide +kernel) t)) step1)
  exact (P53Three.meeting (P53Pair.row3mod9P06 t) (P53Pair.row3mod9P07 t)).mp
    ((ih (57759+147456*t) (AutoRank.sound weights522 ⟨7219,18432,57759,147456⟩ (by decide +kernel) t)) step2)

theorem row6mod27 (t : Nat) (ih : ∀ j, NewDown (13363+55296*t) j → Transfer j) :
    Transfer (13363+55296*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row6mod27P00 t) (P53Pair.row6mod27P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row6mod27P02 t) (P53Pair.row6mod27P03 t)).mp
    ((ih (1710601+7077888*t) (AutoRank.sound weights522 ⟨13363,55296,1710601,7077888⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Pair.row6mod27P04 t) (P53Pair.row6mod27P05 t)).mp
    ((ih (962209+3981312*t) (AutoRank.sound weights522 ⟨13363,55296,962209,3981312⟩ (by decide +kernel) t)) step1)
  exact (P53Three.meeting (P53Pair.row6mod27P06 t) (P53Pair.row6mod27P07 t)).mp
    ((ih (106911+442368*t) (AutoRank.sound weights522 ⟨13363,55296,106911,442368⟩ (by decide +kernel) t)) step2)

theorem row15mod27 (t : Nat) (ih : ∀ j, NewDown (31795+55296*t) j → Transfer j) :
    Transfer (31795+55296*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row15mod27P00 t) (P53Pair.row15mod27P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row15mod27P02 t) (P53Pair.row15mod27P03 t)).mp
    ((ih (4069897+7077888*t) (AutoRank.sound weights522 ⟨31795,55296,4069897,7077888⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Pair.row15mod27P04 t) (P53Pair.row15mod27P05 t)).mp
    ((ih (2289313+3981312*t) (AutoRank.sound weights522 ⟨31795,55296,2289313,3981312⟩ (by decide +kernel) t)) step1)
  exact (P53Three.meeting (P53Pair.row15mod27P06 t) (P53Pair.row15mod27P07 t)).mp
    ((ih (254367+442368*t) (AutoRank.sound weights522 ⟨31795,55296,254367,442368⟩ (by decide +kernel) t)) step2)

theorem row24mod27 (t : Nat) (ih : ∀ j, NewDown (50227+55296*t) j → Transfer j) :
    Transfer (50227+55296*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row24mod27P00 t) (P53Pair.row24mod27P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row24mod27P02 t) (P53Pair.row24mod27P03 t)).mp
    ((ih (1428697+1572864*t) (AutoRank.sound weights522 ⟨50227,55296,1428697,1572864⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Pair.row24mod27P04 t) (P53Pair.row24mod27P05 t)).mp
    ((ih (1017109+1119744*t) (AutoRank.sound weights522 ⟨50227,55296,1017109,1119744⟩ (by decide +kernel) t)) step1)
  exact (P53Three.meeting (P53Pair.row24mod27P06 t) (P53Pair.row24mod27P07 t)).mp
    ((ih (1607283+1769472*t) (AutoRank.sound weights522 ⟨50227,55296,1607283,1769472⟩ (by decide +kernel) t)) step2)

theorem row2mod9 (t : Nat) (ih : ∀ j, NewDown (5171+18432*t) j → Transfer j) :
    Transfer (5171+18432*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row2mod9P00 t) (P53Pair.row2mod9P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row2mod9P02 t) (P53Pair.row2mod9P03 t)).mp
    ((ih (1765387+6291456*t) (AutoRank.sound weights522 ⟨5171,18432,1765387,6291456⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Pair.row2mod9P04 t) (P53Pair.row2mod9P05 t)).mp
    ((ih (3530713+12582912*t) (AutoRank.sound weights522 ⟨5171,18432,3530713,12582912⟩ (by decide +kernel) t)) step1)
  have step3 := (P53Three.meeting (P53Pair.row2mod9P06 t) (P53Pair.row2mod9P07 t)).mp
    ((ih (837853+2985984*t) (AutoRank.sound weights522 ⟨5171,18432,837853,2985984⟩ (by decide +kernel) t)) step2)
  have step4 := (P53Three.meeting (P53Pair.row2mod9P08 t) (P53Pair.row2mod9P09 t)).mp
    ((ih (34909+124416*t) (AutoRank.sound weights522 ⟨5171,18432,34909,124416⟩ (by decide +kernel) t)) step3)
  have step5 := (P53Three.meeting (P53Pair.row2mod9P10 t) (P53Pair.row2mod9P11 t)).mp
    ((ih (62059+221184*t) (AutoRank.sound weights522 ⟨5171,18432,62059,221184⟩ (by decide +kernel) t)) step4)
  have step6 := (P53Three.meeting (P53Pair.row2mod9P12 t) (P53Pair.row2mod9P13 t)).mp
    ((ih (23269+82944*t) (AutoRank.sound weights522 ⟨5171,18432,23269,82944⟩ (by decide +kernel) t)) step5)
  have step7 := (P53Three.meeting (P53Pair.row2mod9P14 t) (P53Pair.row2mod9P15 t)).mp
    ((ih (1765051+6291456*t) (AutoRank.sound weights522 ⟨5171,18432,1765051,6291456⟩ (by decide +kernel) t)) step6)
  have step8 := (P53Three.meeting (P53Pair.row2mod9P16 t) (P53Pair.row2mod9P17 t)).mp
    ((ih (496417+1769472*t) (AutoRank.sound weights522 ⟨5171,18432,496417,1769472⟩ (by decide +kernel) t)) step7)
  exact (P53Three.meeting (P53Pair.row2mod9P18 t) (P53Pair.row2mod9P19 t)).mp
    ((ih (220627+786432*t) (AutoRank.sound weights522 ⟨5171,18432,220627,786432⟩ (by decide +kernel) t)) step8)

theorem row8mod9 (t : Nat) (ih : ∀ j, NewDown (17459+18432*t) j → Transfer j) :
    Transfer (17459+18432*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row8mod9P00 t) (P53Pair.row8mod9P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row8mod9P02 t) (P53Pair.row8mod9P03 t)).mp
    ((ih (11919367+12582912*t) (AutoRank.sound weights522 ⟨17459,18432,11919367,12582912⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Pair.row8mod9P04 t) (P53Pair.row8mod9P05 t)).mp
    ((ih (4469745+4718592*t) (AutoRank.sound weights522 ⟨17459,18432,4469745,4718592⟩ (by decide +kernel) t)) step1)
  have step3 := (P53Three.meeting (P53Pair.row8mod9P06 t) (P53Pair.row8mod9P07 t)).mp
    ((ih (10056927+10616832*t) (AutoRank.sound weights522 ⟨17459,18432,10056927,10616832⟩ (by decide +kernel) t)) step2)
  have step4 := (P53Three.meeting (P53Pair.row8mod9P08 t) (P53Pair.row8mod9P09 t)).mp
    ((ih (2828509+2985984*t) (AutoRank.sound weights522 ⟨17459,18432,2828509,2985984⟩ (by decide +kernel) t)) step3)
  have step5 := (P53Three.meeting (P53Pair.row8mod9P10 t) (P53Pair.row8mod9P11 t)).mp
    ((ih (117853+124416*t) (AutoRank.sound weights522 ⟨17459,18432,117853,124416⟩ (by decide +kernel) t)) step4)
  exact (P53Three.meeting (P53Pair.row8mod9P12 t) (P53Pair.row8mod9P13 t)).mp
    ((ih (186235+196608*t) (AutoRank.sound weights522 ⟨17459,18432,186235,196608⟩ (by decide +kernel) t)) step5)

theorem row14mod27 (t : Nat) (ih : ∀ j, NewDown (29747+55296*t) j → Transfer j) :
    Transfer (29747+55296*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row14mod27P00 t) (P53Pair.row14mod27P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row14mod27P02 t) (P53Pair.row14mod27P03 t)).mp
    ((ih (19831+36864*t) (AutoRank.sound weights522 ⟨29747,55296,19831,36864⟩ (by decide +kernel) t)) step0)
  exact (P53Three.meeting (P53Pair.row14mod27P04 t) (P53Pair.row14mod27P05 t)).mp
    ((ih (317307+589824*t) (AutoRank.sound weights522 ⟨29747,55296,317307,589824⟩ (by decide +kernel) t)) step1)

theorem row23mod27 (t : Nat) (ih : ∀ j, NewDown (48179+55296*t) j → Transfer j) :
    Transfer (48179+55296*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row23mod27P00 t) (P53Pair.row23mod27P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row23mod27P02 t) (P53Pair.row23mod27P03 t)).mp
    ((ih (32119+36864*t) (AutoRank.sound weights522 ⟨48179,55296,32119,36864⟩ (by decide +kernel) t)) step0)
  exact (P53Three.meeting (P53Pair.row23mod27P04 t) (P53Pair.row23mod27P05 t)).mp
    ((ih (513915+589824*t) (AutoRank.sound weights522 ⟨48179,55296,513915,589824⟩ (by decide +kernel) t)) step1)

theorem row5mod81 (t : Nat) (ih : ∀ j, NewDown (11315+165888*t) j → Transfer j) :
    Transfer (11315+165888*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row5mod81P00 t) (P53Pair.row5mod81P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row5mod81P02 t) (P53Pair.row5mod81P03 t)).mp
    ((ih (40233+589824*t) (AutoRank.sound weights522 ⟨11315,165888,40233,589824⟩ (by decide +kernel) t)) step0)
  exact (P53Three.meeting (P53Pair.row5mod81P04 t) (P53Pair.row5mod81P05 t)).mp
    ((ih (214579+3145728*t) (AutoRank.sound weights522 ⟨11315,165888,214579,3145728⟩ (by decide +kernel) t)) step1)

theorem row32mod81 (t : Nat) (ih : ∀ j, NewDown (66611+165888*t) j → Transfer j) :
    Transfer (66611+165888*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row32mod81P00 t) (P53Pair.row32mod81P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row32mod81P02 t) (P53Pair.row32mod81P03 t)).mp
    ((ih (44407+110592*t) (AutoRank.sound weights522 ⟨66611,165888,44407,110592⟩ (by decide +kernel) t)) step0)
  exact (P53Three.meeting (P53Pair.row32mod81P04 t) (P53Pair.row32mod81P05 t)).mp
    ((ih (710523+1769472*t) (AutoRank.sound weights522 ⟨66611,165888,710523,1769472⟩ (by decide +kernel) t)) step1)

theorem row59mod81 (t : Nat) (ih : ∀ j, NewDown (121907+165888*t) j → Transfer j) :
    Transfer (121907+165888*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row59mod81P00 t) (P53Pair.row59mod81P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row59mod81P02 t) (P53Pair.row59mod81P03 t)).mp
    ((ih (81271+110592*t) (AutoRank.sound weights522 ⟨121907,165888,81271,110592⟩ (by decide +kernel) t)) step0)
  exact (P53Three.meeting (P53Pair.row59mod81P04 t) (P53Pair.row59mod81P05 t)).mp
    ((ih (1300347+1769472*t) (AutoRank.sound weights522 ⟨121907,165888,1300347,1769472⟩ (by decide +kernel) t)) step1)

theorem row4mod12 (t : Nat) (ih : ∀ j, NewDown (8533+24576*t) j → Transfer j) :
    Transfer (8533+24576*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row4mod12P00 t) (P53Pair.row4mod12P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row4mod12P02 t) (P53Pair.row4mod12P03 t)).mp
    ((ih (51207+147456*t) (AutoRank.sound weights522 ⟨8533,24576,51207,147456⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Pair.row4mod12P04 t) (P53Pair.row4mod12P05 t)).mp
    ((ih (129619+373248*t) (AutoRank.sound weights522 ⟨8533,24576,129619,373248⟩ (by decide +kernel) t)) step1)
  have step3 := (P53Three.meeting (P53Pair.row4mod12P06 t) (P53Pair.row4mod12P07 t)).mp
    ((ih (1843467+5308416*t) (AutoRank.sound weights522 ⟨8533,24576,1843467,5308416⟩ (by decide +kernel) t)) step2)
  have step4 := (P53Three.meeting (P53Pair.row4mod12P08 t) (P53Pair.row4mod12P09 t)).mp
    ((ih (4369675+12582912*t) (AutoRank.sound weights522 ⟨8533,24576,4369675,12582912⟩ (by decide +kernel) t)) step3)
  have step5 := (P53Three.meeting (P53Pair.row4mod12P10 t) (P53Pair.row4mod12P11 t)).mp
    ((ih (38401+110592*t) (AutoRank.sound weights522 ⟨8533,24576,38401,110592⟩ (by decide +kernel) t)) step4)
  have step6 := (P53Three.meeting (P53Pair.row4mod12P12 t) (P53Pair.row4mod12P13 t)).mp
    ((ih (3276949+9437184*t) (AutoRank.sound weights522 ⟨8533,24576,3276949,9437184⟩ (by decide +kernel) t)) step5)
  have step7 := (P53Three.meeting (P53Pair.row4mod12P14 t) (P53Pair.row4mod12P15 t)).mp
    ((ih (4915453+14155776*t) (AutoRank.sound weights522 ⟨8533,24576,4915453,14155776⟩ (by decide +kernel) t)) step6)
  have step8 := (P53Three.meeting (P53Pair.row4mod12P16 t) (P53Pair.row4mod12P17 t)).mp
    ((ih (656133+1889568*t) (AutoRank.sound weights522 ⟨8533,24576,656133,1889568⟩ (by decide +kernel) t)) step7)
  exact (P53Three.meeting (P53Pair.row4mod12P18 t) (P53Pair.row4mod12P19 t)).mp
    ((ih (1638483+4718592*t) (AutoRank.sound weights522 ⟨8533,24576,1638483,4718592⟩ (by decide +kernel) t)) step8)

theorem row10mod12 (t : Nat) (ih : ∀ j, NewDown (20821+24576*t) j → Transfer j) :
    Transfer (20821+24576*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row10mod12P00 t) (P53Pair.row10mod12P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row10mod12P02 t) (P53Pair.row10mod12P03 t)).mp
    ((ih (124935+147456*t) (AutoRank.sound weights522 ⟨20821,24576,124935,147456⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Pair.row10mod12P04 t) (P53Pair.row10mod12P05 t)).mp
    ((ih (316243+373248*t) (AutoRank.sound weights522 ⟨20821,24576,316243,373248⟩ (by decide +kernel) t)) step1)
  have step3 := (P53Three.meeting (P53Pair.row10mod12P06 t) (P53Pair.row10mod12P07 t)).mp
    ((ih (499737+589824*t) (AutoRank.sound weights522 ⟨20821,24576,499737,589824⟩ (by decide +kernel) t)) step2)
  exact (P53Three.meeting (P53Pair.row10mod12P08 t) (P53Pair.row10mod12P09 t)).mp
    ((ih (79059+93312*t) (AutoRank.sound weights522 ⟨20821,24576,79059,93312⟩ (by decide +kernel) t)) step3)

theorem row0mod6 (t : Nat) (ih : ∀ j, NewDown (341+12288*t) j → Transfer j) :
    Transfer (341+12288*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Phase341.row0mod6P00 t) (P53Phase341.row0mod6P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row0mod6P02 t) (P53Phase341.row0mod6P03 t)).mp
    ((ih (769+27648*t) (AutoRank.sound weights522 ⟨341,12288,769,27648⟩ (by decide +kernel) t)) step0)
  exact (P53Three.meeting (P53Phase341.row0mod6P04 t) (P53Phase341.row0mod6P05 t)).mp
    ((ih (65685+2359296*t) (AutoRank.sound weights522 ⟨341,12288,65685,2359296⟩ (by decide +kernel) t)) step1)

theorem row2mod6 (t : Nat) (ih : ∀ j, NewDown (4437+12288*t) j → Transfer j) :
    Transfer (4437+12288*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Phase341.row2mod6P00 t) (P53Phase341.row2mod6P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row2mod6P02 t) (P53Phase341.row2mod6P03 t)).mp
    ((ih (9985+27648*t) (AutoRank.sound weights522 ⟨4437,12288,9985,27648⟩ (by decide +kernel) t)) step0)
  exact (P53Three.meeting (P53Phase341.row2mod6P04 t) (P53Phase341.row2mod6P05 t)).mp
    ((ih (852117+2359296*t) (AutoRank.sound weights522 ⟨4437,12288,852117,2359296⟩ (by decide +kernel) t)) step1)

theorem row3mod4 (t : Nat) (ih : ∀ j, NewDown (6485+8192*t) j → Transfer j) :
    Transfer (6485+8192*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Phase341.row3mod4P00 t) (P53Phase341.row3mod4P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row3mod4P02 t) (P53Phase341.row3mod4P03 t)).mp
    ((ih (8209+10368*t) (AutoRank.sound weights522 ⟨6485,8192,8209,10368⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row3mod4P04 t) (P53Phase341.row3mod4P05 t)).mp
    ((ih (131355+165888*t) (AutoRank.sound weights522 ⟨6485,8192,131355,165888⟩ (by decide +kernel) t)) step1)
  have step3 := (P53Three.meeting (P53Phase341.row3mod4P06 t) (P53Phase341.row3mod4P07 t)).mp
    ((ih (1401127+1769472*t) (AutoRank.sound weights522 ⟨6485,8192,1401127,1769472⟩ (by decide +kernel) t)) step2)
  have step4 := (P53Three.meeting (P53Phase341.row3mod4P08 t) (P53Phase341.row3mod4P09 t)).mp
    ((ih (58377+73728*t) (AutoRank.sound weights522 ⟨6485,8192,58377,73728⟩ (by decide +kernel) t)) step3)
  exact (P53Three.meeting (P53Phase341.row3mod4P10 t) (P53Phase341.row3mod4P11 t)).mp
    ((ih (311347+393216*t) (AutoRank.sound weights522 ⟨6485,8192,311347,393216⟩ (by decide +kernel) t)) step4)

theorem row5mod8 (t : Nat) (ih : ∀ j, NewDown (10581+16384*t) j → Transfer j) :
    Transfer (10581+16384*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Phase341.row5mod8P00 t) (P53Phase341.row5mod8P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row5mod8P02 t) (P53Phase341.row5mod8P03 t)).mp
    ((ih (35719+55296*t) (AutoRank.sound weights522 ⟨10581,16384,35719,55296⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row5mod8P04 t) (P53Phase341.row5mod8P05 t)).mp
    ((ih (1285909+1990656*t) (AutoRank.sound weights522 ⟨10581,16384,1285909,1990656⟩ (by decide +kernel) t)) step1)
  have step3 := (P53Three.meeting (P53Phase341.row5mod8P06 t) (P53Phase341.row5mod8P07 t)).mp
    ((ih (241107+373248*t) (AutoRank.sound weights522 ⟨10581,16384,241107,373248⟩ (by decide +kernel) t)) step2)
  have step4 := (P53Three.meeting (P53Phase341.row5mod8P08 t) (P53Phase341.row5mod8P09 t)).mp
    ((ih (47623+73728*t) (AutoRank.sound weights522 ⟨10581,16384,47623,73728⟩ (by decide +kernel) t)) step3)
  exact (P53Three.meeting (P53Phase341.row5mod8P10 t) (P53Phase341.row5mod8P11 t)).mp
    ((ih (380989+589824*t) (AutoRank.sound weights522 ⟨10581,16384,380989,589824⟩ (by decide +kernel) t)) step4)

theorem row1mod16 (t : Nat) (_ih : ∀ j, NewDown (2389+32768*t) j → Transfer j) :
    Transfer (2389+32768*t) := by
  intro hx
  exact (P53Three.meeting (P53Phase341.row1mod16P00 t) (P53Phase341.row1mod16P01 t)).mp hx

theorem row9mod96 (t : Nat) (ih : ∀ j, NewDown (18773+196608*t) j → Transfer j) :
    Transfer (18773+196608*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Phase341.row9mod96P00 t) (P53Phase341.row9mod96P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row9mod96P02 t) (P53Phase341.row9mod96P03 t)).mp
    ((ih (21121+221184*t) (AutoRank.sound weights522 ⟨18773,196608,21121,221184⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row9mod96P04 t) (P53Phase341.row9mod96P05 t)).mp
    ((ih (112641+1179648*t) (AutoRank.sound weights522 ⟨18773,196608,112641,1179648⟩ (by decide +kernel) t)) step1)
  have step3 := (P53Three.meeting (P53Phase341.row9mod96P06 t) (P53Phase341.row9mod96P07 t)).mp
    ((ih (2027551+21233664*t) (AutoRank.sound weights522 ⟨18773,196608,2027551,21233664⟩ (by decide +kernel) t)) step2)
  have step4 := (P53Three.meeting (P53Phase341.row9mod96P08 t) (P53Phase341.row9mod96P09 t)).mp
    ((ih (2703399+28311552*t) (AutoRank.sound weights522 ⟨18773,196608,2703399,28311552⟩ (by decide +kernel) t)) step3)
  have step5 := (P53Three.meeting (P53Phase341.row9mod96P10 t) (P53Phase341.row9mod96P11 t)).mp
    ((ih (1351653+14155776*t) (AutoRank.sound weights522 ⟨18773,196608,1351653,14155776⟩ (by decide +kernel) t)) step4)
  have step6 := (P53Three.meeting (P53Phase341.row9mod96P12 t) (P53Phase341.row9mod96P13 t)).mp
    ((ih (47517+497664*t) (AutoRank.sound weights522 ⟨18773,196608,47517,497664⟩ (by decide +kernel) t)) step5)
  exact (P53Three.meeting (P53Phase341.row9mod96P14 t) (P53Phase341.row9mod96P15 t)).mp
    ((ih (37543+393216*t) (AutoRank.sound weights522 ⟨18773,196608,37543,393216⟩ (by decide +kernel) t)) step6)

theorem row41mod96 (t : Nat) (ih : ∀ j, NewDown (84309+196608*t) j → Transfer j) :
    Transfer (84309+196608*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Phase341.row41mod96P00 t) (P53Phase341.row41mod96P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row41mod96P02 t) (P53Phase341.row41mod96P03 t)).mp
    ((ih (1011763+2359296*t) (AutoRank.sound weights522 ⟨84309,196608,1011763,2359296⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row41mod96P04 t) (P53Phase341.row41mod96P05 t)).mp
    ((ih (21584347+50331648*t) (AutoRank.sound weights522 ⟨84309,196608,21584347,50331648⟩ (by decide +kernel) t)) step1)
  exact (P53Three.meeting (P53Phase341.row41mod96P06 t) (P53Phase341.row41mod96P07 t)).mp
    ((ih (8094163+18874368*t) (AutoRank.sound weights522 ⟨84309,196608,8094163,18874368⟩ (by decide +kernel) t)) step2)

theorem row73mod96 (t : Nat) (ih : ∀ j, NewDown (149845+196608*t) j → Transfer j) :
    Transfer (149845+196608*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Phase341.row73mod96P00 t) (P53Phase341.row73mod96P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row73mod96P02 t) (P53Phase341.row73mod96P03 t)).mp
    ((ih (168577+221184*t) (AutoRank.sound weights522 ⟨149845,196608,168577,221184⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row73mod96P04 t) (P53Phase341.row73mod96P05 t)).mp
    ((ih (38360497+50331648*t) (AutoRank.sound weights522 ⟨149845,196608,38360497,50331648⟩ (by decide +kernel) t)) step1)
  have step3 := (P53Three.meeting (P53Phase341.row73mod96P06 t) (P53Phase341.row73mod96P07 t)).mp
    ((ih (61446099+80621568*t) (AutoRank.sound weights522 ⟨149845,196608,61446099,80621568⟩ (by decide +kernel) t)) step2)
  have step4 := (P53Three.meeting (P53Phase341.row73mod96P08 t) (P53Phase341.row73mod96P09 t)).mp
    ((ih (1706835+2239488*t) (AutoRank.sound weights522 ⟨149845,196608,1706835,2239488⟩ (by decide +kernel) t)) step3)
  exact (P53Three.meeting (P53Phase341.row73mod96P10 t) (P53Phase341.row73mod96P11 t)).mp
    ((ih (19180243+25165824*t) (AutoRank.sound weights522 ⟨149845,196608,19180243,25165824⟩ (by decide +kernel) t)) step4)

theorem row25mod96 (t : Nat) (ih : ∀ j, NewDown (51541+196608*t) j → Transfer j) :
    Transfer (51541+196608*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Phase341.row25mod96P00 t) (P53Phase341.row25mod96P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row25mod96P02 t) (P53Phase341.row25mod96P03 t)).mp
    ((ih (57985+221184*t) (AutoRank.sound weights522 ⟨51541,196608,57985,221184⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row25mod96P04 t) (P53Phase341.row25mod96P05 t)).mp
    ((ih (824665+3145728*t) (AutoRank.sound weights522 ⟨51541,196608,824665,3145728⟩ (by decide +kernel) t)) step1)
  have step3 := (P53Three.meeting (P53Phase341.row25mod96P06 t) (P53Phase341.row25mod96P07 t)).mp
    ((ih (7421991+28311552*t) (AutoRank.sound weights522 ⟨51541,196608,7421991,28311552⟩ (by decide +kernel) t)) step2)
  have step4 := (P53Three.meeting (P53Phase341.row25mod96P08 t) (P53Phase341.row25mod96P09 t)).mp
    ((ih (4831+18432*t) (AutoRank.sound weights522 ⟨51541,196608,4831,18432⟩ (by decide +kernel) t)) step3)
  have step5 := (P53Three.meeting (P53Phase341.row25mod96P10 t) (P53Phase341.row25mod96P11 t)).mp
    ((ih (38653+147456*t) (AutoRank.sound weights522 ⟨51541,196608,38653,147456⟩ (by decide +kernel) t)) step4)
  exact (P53Three.meeting (P53Phase341.row25mod96P12 t) (P53Phase341.row25mod96P13 t)).mp
    ((ih (12883+49152*t) (AutoRank.sound weights522 ⟨51541,196608,12883,49152⟩ (by decide +kernel) t)) step5)

theorem row57mod96 (t : Nat) (ih : ∀ j, NewDown (117077+196608*t) j → Transfer j) :
    Transfer (117077+196608*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Phase341.row57mod96P00 t) (P53Phase341.row57mod96P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row57mod96P02 t) (P53Phase341.row57mod96P03 t)).mp
    ((ih (131713+221184*t) (AutoRank.sound weights522 ⟨117077,196608,131713,221184⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row57mod96P04 t) (P53Phase341.row57mod96P05 t)).mp
    ((ih (5619729+9437184*t) (AutoRank.sound weights522 ⟨117077,196608,5619729,9437184⟩ (by decide +kernel) t)) step1)
  have step3 := (P53Three.meeting (P53Phase341.row57mod96P06 t) (P53Phase341.row57mod96P07 t)).mp
    ((ih (2667175+4478976*t) (AutoRank.sound weights522 ⟨117077,196608,2667175,4478976⟩ (by decide +kernel) t)) step2)
  have step4 := (P53Three.meeting (P53Phase341.row57mod96P08 t) (P53Phase341.row57mod96P09 t)).mp
    ((ih (8429541+14155776*t) (AutoRank.sound weights522 ⟨117077,196608,8429541,14155776⟩ (by decide +kernel) t)) step3)
  have step5 := (P53Three.meeting (P53Phase341.row57mod96P10 t) (P53Phase341.row57mod96P11 t)).mp
    ((ih (296349+497664*t) (AutoRank.sound weights522 ⟨117077,196608,296349,497664⟩ (by decide +kernel) t)) step4)
  exact (P53Three.meeting (P53Phase341.row57mod96P12 t) (P53Phase341.row57mod96P13 t)).mp
    ((ih (234151+393216*t) (AutoRank.sound weights522 ⟨117077,196608,234151,393216⟩ (by decide +kernel) t)) step5)

theorem row89mod288 (t : Nat) (ih : ∀ j, NewDown (182613+589824*t) j → Transfer j) :
    Transfer (182613+589824*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Phase341.row89mod288P00 t) (P53Phase341.row89mod288P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row89mod288P02 t) (P53Phase341.row89mod288P03 t)).mp
    ((ih (205441+663552*t) (AutoRank.sound weights522 ⟨182613,589824,205441,663552⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row89mod288P04 t) (P53Phase341.row89mod288P05 t)).mp
    ((ih (8765457+28311552*t) (AutoRank.sound weights522 ⟨182613,589824,8765457,28311552⟩ (by decide +kernel) t)) step1)
  have step3 := (P53Three.meeting (P53Phase341.row89mod288P06 t) (P53Phase341.row89mod288P07 t)).mp
    ((ih (4160167+13436928*t) (AutoRank.sound weights522 ⟨182613,589824,4160167,13436928⟩ (by decide +kernel) t)) step2)
  have step4 := (P53Three.meeting (P53Phase341.row89mod288P08 t) (P53Phase341.row89mod288P09 t)).mp
    ((ih (17119+55296*t) (AutoRank.sound weights522 ⟨182613,589824,17119,55296⟩ (by decide +kernel) t)) step3)
  have step5 := (P53Three.meeting (P53Phase341.row89mod288P10 t) (P53Phase341.row89mod288P11 t)).mp
    ((ih (136957+442368*t) (AutoRank.sound weights522 ⟨182613,589824,136957,442368⟩ (by decide +kernel) t)) step4)
  exact (P53Three.meeting (P53Phase341.row89mod288P12 t) (P53Phase341.row89mod288P13 t)).mp
    ((ih (45651+147456*t) (AutoRank.sound weights522 ⟨182613,589824,45651,147456⟩ (by decide +kernel) t)) step5)

theorem row185mod288 (t : Nat) (ih : ∀ j, NewDown (379221+589824*t) j → Transfer j) :
    Transfer (379221+589824*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Phase341.row185mod288P00 t) (P53Phase341.row185mod288P01 t)).mp hx
  have step1 := (P53Three.meeting (P53Phase341.row185mod288P02 t) (P53Phase341.row185mod288P03 t)).mp
    ((ih (426625+663552*t) (AutoRank.sound weights522 ⟨379221,589824,426625,663552⟩ (by decide +kernel) t)) step0)
  have step2 := (P53Three.meeting (P53Phase341.row185mod288P04 t) (P53Phase341.row185mod288P05 t)).mp
    ((ih (18202641+28311552*t) (AutoRank.sound weights522 ⟨379221,589824,18202641,28311552⟩ (by decide +kernel) t)) step1)
  have step3 := (P53Three.meeting (P53Phase341.row185mod288P06 t) (P53Phase341.row185mod288P07 t)).mp
    ((ih (8639143+13436928*t) (AutoRank.sound weights522 ⟨379221,589824,8639143,13436928⟩ (by decide +kernel) t)) step2)
  have step4 := (P53Three.meeting (P53Phase341.row185mod288P08 t) (P53Phase341.row185mod288P09 t)).mp
    ((ih (35551+55296*t) (AutoRank.sound weights522 ⟨379221,589824,35551,55296⟩ (by decide +kernel) t)) step3)
  have step5 := (P53Three.meeting (P53Phase341.row185mod288P10 t) (P53Phase341.row185mod288P11 t)).mp
    ((ih (284413+442368*t) (AutoRank.sound weights522 ⟨379221,589824,284413,442368⟩ (by decide +kernel) t)) step4)
  exact (P53Three.meeting (P53Phase341.row185mod288P12 t) (P53Phase341.row185mod288P13 t)).mp
    ((ih (94803+147456*t) (AutoRank.sound weights522 ⟨379221,589824,94803,147456⟩ (by decide +kernel) t)) step5)

theorem row281mod288 (t : Nat) (ih : ∀ j, NewDown (575829+589824*t) j → Transfer j) :
    Transfer (575829+589824*t) := by
  intro hx
  have step0 := (P53Three.meeting (P53Phase341.row281mod288P00 t) (P53Phase341.row281mod288P01 t)).mp hx
  exact (P53Three.meeting (P53Phase341.row281mod288P02 t) (P53Phase341.row281mod288P03 t)).mp
    ((ih (1535545+1572864*t) (AutoRank.sound weights522 ⟨575829,589824,1535545,1572864⟩ (by decide +kernel) t)) step0)


theorem all1075 (q : Nat) (ih : ∀ j, NewDown (1075+2048*q) j → Transfer j) :
    Transfer (1075+2048*q) := by
  rcases P53Pair.cover1075 q with h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : 1075+2048*q=3123+6144*(q/3) := by omega
    rw [eq] at ih ⊢
    exact row1mod3 (q/3) ih
  · have eq : 1075+2048*q=1075+18432*(q/9) := by omega
    rw [eq] at ih ⊢
    exact row0mod9 (q/9) ih
  · have eq : 1075+2048*q=7219+18432*(q/9) := by omega
    rw [eq] at ih ⊢
    exact row3mod9 (q/9) ih
  · have eq : 1075+2048*q=13363+55296*(q/27) := by omega
    rw [eq] at ih ⊢
    exact row6mod27 (q/27) ih
  · have eq : 1075+2048*q=31795+55296*(q/27) := by omega
    rw [eq] at ih ⊢
    exact row15mod27 (q/27) ih
  · have eq : 1075+2048*q=50227+55296*(q/27) := by omega
    rw [eq] at ih ⊢
    exact row24mod27 (q/27) ih
  · have eq : 1075+2048*q=5171+18432*(q/9) := by omega
    rw [eq] at ih ⊢
    exact row2mod9 (q/9) ih
  · have eq : 1075+2048*q=17459+18432*(q/9) := by omega
    rw [eq] at ih ⊢
    exact row8mod9 (q/9) ih
  · have eq : 1075+2048*q=29747+55296*(q/27) := by omega
    rw [eq] at ih ⊢
    exact row14mod27 (q/27) ih
  · have eq : 1075+2048*q=48179+55296*(q/27) := by omega
    rw [eq] at ih ⊢
    exact row23mod27 (q/27) ih
  · have eq : 1075+2048*q=11315+165888*(q/81) := by omega
    rw [eq] at ih ⊢
    exact row5mod81 (q/81) ih
  · have eq : 1075+2048*q=66611+165888*(q/81) := by omega
    rw [eq] at ih ⊢
    exact row32mod81 (q/81) ih
  · have eq : 1075+2048*q=121907+165888*(q/81) := by omega
    rw [eq] at ih ⊢
    exact row59mod81 (q/81) ih

theorem transfer1075 (i : Nat) (phase : i%2048=1075) (ih : ∀ j, NewDown i j → Transfer j) :
    Transfer i := by
  have eq : i = 1075+2048*(i/2048) := by omega
  rw [eq] at ih ⊢
  exact all1075 (i/2048) ih


theorem all341 (q : Nat) (ih : ∀ j, NewDown (341+2048*q) j → Transfer j) :
    Transfer (341+2048*q) := by
  rcases P53Pair.cover341 q with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : 341+2048*q=341+12288*(q/6) := by omega
    rw [eq] at ih ⊢
    exact row0mod6 (q/6) ih
  · have eq : 341+2048*q=4437+12288*(q/6) := by omega
    rw [eq] at ih ⊢
    exact row2mod6 (q/6) ih
  · have eq : 341+2048*q=6485+8192*(q/4) := by omega
    rw [eq] at ih ⊢
    exact row3mod4 (q/4) ih
  · have eq : 341+2048*q=10581+16384*(q/8) := by omega
    rw [eq] at ih ⊢
    exact row5mod8 (q/8) ih
  · have eq : 341+2048*q=2389+32768*(q/16) := by omega
    rw [eq] at ih ⊢
    exact row1mod16 (q/16) ih
  · have eq : 341+2048*q=18773+196608*(q/96) := by omega
    rw [eq] at ih ⊢
    exact row9mod96 (q/96) ih
  · have eq : 341+2048*q=84309+196608*(q/96) := by omega
    rw [eq] at ih ⊢
    exact row41mod96 (q/96) ih
  · have eq : 341+2048*q=149845+196608*(q/96) := by omega
    rw [eq] at ih ⊢
    exact row73mod96 (q/96) ih
  · have eq : 341+2048*q=51541+196608*(q/96) := by omega
    rw [eq] at ih ⊢
    exact row25mod96 (q/96) ih
  · have eq : 341+2048*q=117077+196608*(q/96) := by omega
    rw [eq] at ih ⊢
    exact row57mod96 (q/96) ih
  · have eq : 341+2048*q=182613+589824*(q/288) := by omega
    rw [eq] at ih ⊢
    exact row89mod288 (q/288) ih
  · have eq : 341+2048*q=379221+589824*(q/288) := by omega
    rw [eq] at ih ⊢
    exact row185mod288 (q/288) ih
  · have eq : 341+2048*q=575829+589824*(q/288) := by omega
    rw [eq] at ih ⊢
    exact row281mod288 (q/288) ih
  · have eq : 341+2048*q=8533+24576*(q/12) := by omega
    rw [eq] at ih ⊢
    exact row4mod12 (q/12) ih
  · have eq : 341+2048*q=20821+24576*(q/12) := by omega
    rw [eq] at ih ⊢
    exact row10mod12 (q/12) ih

theorem transfer341 (i : Nat) (phase : i%2048=341) (ih : ∀ j, NewDown i j → Transfer j) :
    Transfer i := by
  have eq : i = 341+2048*(i/2048) := by omega
  rw [eq] at ih ⊢
  exact all341 (i/2048) ih


#print axioms transfer341
#print axioms transfer1075
end TailPairStrict
