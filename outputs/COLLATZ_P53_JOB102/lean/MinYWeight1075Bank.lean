import MinYWeight1075
namespace MinYWeight1075Bank
open MinYWeightSupport MinYWeight1075
def Y (i : Nat) := 27*i+20
def R (i : Nat) := wt i sectors*(2*i+1)
def Source (a : Nat) : Prop :=
  ∃ j k l, j%2=1 ∧ 4096*R j<729*R a ∧ iter k (Y a)=iter l (Y j)
theorem origin (a : Nat) (H : a%2048=1075) : 63472558907≤wt a sectors := by
    unfold sectors
    simp only [wt,H,if_pos rfl]
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
theorem path0L (t : Nat) : iter 7 (84341+165888*t)=17792+34992*t := by
  have S0 : F (84341+165888*t)=126512+248832*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (126512+248832*t)=63256+124416*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (63256+124416*t)=31628+62208*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (31628+62208*t)=15814+31104*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (15814+31104*t)=7907+15552*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (7907+15552*t)=11861+23328*t := by unfold F; rw [if_neg (by omega)]; omega
  have S6 : F (11861+23328*t)=17792+34992*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6]
theorem path0R (t : Nat) : iter 10 (674777+1327104*t)=17792+34992*t := by
  have S0 : F (674777+1327104*t)=1012166+1990656*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (1012166+1990656*t)=506083+995328*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (506083+995328*t)=759125+1492992*t := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (759125+1492992*t)=1138688+2239488*t := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (1138688+2239488*t)=569344+1119744*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (569344+1119744*t)=284672+559872*t := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (284672+559872*t)=142336+279936*t := by unfold F; rw [if_pos (by omega)]; omega
  have S7 : F (142336+279936*t)=71168+139968*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (71168+139968*t)=35584+69984*t := by unfold F; rw [if_pos (by omega)]; omega
  have S9 : F (35584+69984*t)=17792+34992*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9]
theorem row0 (t : Nat) : Source (3123+6144*t) := by
  refine ⟨24991+49152*t,7,10,by omega,?_,?_⟩
  · have W : wt (24991+49152*t) sectors=1 := by
      apply weightOne
      · omega
      · omega
      · rw [show (24991+49152*t)%2048=415 by omega]
        decide +kernel
    have L := origin (3123+6144*t) (by omega)
    have P := Nat.mul_le_mul_right (2*(3123+6144*t)+1) L
    unfold R
    rw [W]
    omega
  · unfold Y
    rw [show 27*(3123+6144*t)+20=84341+165888*t by omega,
        show 27*(24991+49152*t)+20=674777+1327104*t by omega,
        path0L,path0R]
theorem path1L (t : Nat) : iter 7 (29045+497664*t)=6128+104976*t := by
  have S0 : F (29045+497664*t)=43568+746496*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (43568+746496*t)=21784+373248*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (21784+373248*t)=10892+186624*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (10892+186624*t)=5446+93312*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (5446+93312*t)=2723+46656*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (2723+46656*t)=4085+69984*t := by unfold F; rw [if_neg (by omega)]; omega
  have S6 : F (4085+69984*t)=6128+104976*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6]
theorem path1R (t : Nat) : iter 10 (232409+3981312*t)=6128+104976*t := by
  have S0 : F (232409+3981312*t)=348614+5971968*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (348614+5971968*t)=174307+2985984*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (174307+2985984*t)=261461+4478976*t := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (261461+4478976*t)=392192+6718464*t := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (392192+6718464*t)=196096+3359232*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (196096+3359232*t)=98048+1679616*t := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (98048+1679616*t)=49024+839808*t := by unfold F; rw [if_pos (by omega)]; omega
  have S7 : F (49024+839808*t)=24512+419904*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (24512+419904*t)=12256+209952*t := by unfold F; rw [if_pos (by omega)]; omega
  have S9 : F (12256+209952*t)=6128+104976*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9]
theorem row1 (t : Nat) : Source (1075+18432*t) := by
  refine ⟨8607+147456*t,7,10,by omega,?_,?_⟩
  · have W : wt (8607+147456*t) sectors=1 := by
      apply weightOne
      · omega
      · omega
      · rw [show (8607+147456*t)%2048=415 by omega]
        decide +kernel
    have L := origin (1075+18432*t) (by omega)
    have P := Nat.mul_le_mul_right (2*(1075+18432*t)+1) L
    unfold R
    rw [W]
    omega
  · unfold Y
    rw [show 27*(1075+18432*t)+20=29045+497664*t by omega,
        show 27*(8607+147456*t)+20=232409+3981312*t by omega,
        path1L,path1R]
theorem path2L (t : Nat) : iter 7 (194933+497664*t)=41120+104976*t := by
  have S0 : F (194933+497664*t)=292400+746496*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (292400+746496*t)=146200+373248*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (146200+373248*t)=73100+186624*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (73100+186624*t)=36550+93312*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (36550+93312*t)=18275+46656*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (18275+46656*t)=27413+69984*t := by unfold F; rw [if_neg (by omega)]; omega
  have S6 : F (27413+69984*t)=41120+104976*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6]
theorem path2R (t : Nat) : iter 10 (1559513+3981312*t)=41120+104976*t := by
  have S0 : F (1559513+3981312*t)=2339270+5971968*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (2339270+5971968*t)=1169635+2985984*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (1169635+2985984*t)=1754453+4478976*t := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (1754453+4478976*t)=2631680+6718464*t := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (2631680+6718464*t)=1315840+3359232*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (1315840+3359232*t)=657920+1679616*t := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (657920+1679616*t)=328960+839808*t := by unfold F; rw [if_pos (by omega)]; omega
  have S7 : F (328960+839808*t)=164480+419904*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (164480+419904*t)=82240+209952*t := by unfold F; rw [if_pos (by omega)]; omega
  have S9 : F (82240+209952*t)=41120+104976*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9]
theorem row2 (t : Nat) : Source (7219+18432*t) := by
  refine ⟨57759+147456*t,7,10,by omega,?_,?_⟩
  · have W : wt (57759+147456*t) sectors=1 := by
      apply weightOne
      · omega
      · omega
      · rw [show (57759+147456*t)%2048=415 by omega]
        decide +kernel
    have L := origin (7219+18432*t) (by omega)
    have P := Nat.mul_le_mul_right (2*(7219+18432*t)+1) L
    unfold R
    rw [W]
    omega
  · unfold Y
    rw [show 27*(7219+18432*t)+20=194933+497664*t by omega,
        show 27*(57759+147456*t)+20=1559513+3981312*t by omega,
        path2L,path2R]
theorem path3L (t : Nat) : iter 7 (360821+1492992*t)=76112+314928*t := by
  have S0 : F (360821+1492992*t)=541232+2239488*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (541232+2239488*t)=270616+1119744*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (270616+1119744*t)=135308+559872*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (135308+559872*t)=67654+279936*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (67654+279936*t)=33827+139968*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (33827+139968*t)=50741+209952*t := by unfold F; rw [if_neg (by omega)]; omega
  have S6 : F (50741+209952*t)=76112+314928*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6]
theorem path3R (t : Nat) : iter 10 (2886617+11943936*t)=76112+314928*t := by
  have S0 : F (2886617+11943936*t)=4329926+17915904*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (4329926+17915904*t)=2164963+8957952*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (2164963+8957952*t)=3247445+13436928*t := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (3247445+13436928*t)=4871168+20155392*t := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (4871168+20155392*t)=2435584+10077696*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (2435584+10077696*t)=1217792+5038848*t := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (1217792+5038848*t)=608896+2519424*t := by unfold F; rw [if_pos (by omega)]; omega
  have S7 : F (608896+2519424*t)=304448+1259712*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (304448+1259712*t)=152224+629856*t := by unfold F; rw [if_pos (by omega)]; omega
  have S9 : F (152224+629856*t)=76112+314928*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9]
theorem row3 (t : Nat) : Source (13363+55296*t) := by
  refine ⟨106911+442368*t,7,10,by omega,?_,?_⟩
  · have W : wt (106911+442368*t) sectors=1 := by
      apply weightOne
      · omega
      · omega
      · rw [show (106911+442368*t)%2048=415 by omega]
        decide +kernel
    have L := origin (13363+55296*t) (by omega)
    have P := Nat.mul_le_mul_right (2*(13363+55296*t)+1) L
    unfold R
    rw [W]
    omega
  · unfold Y
    rw [show 27*(13363+55296*t)+20=360821+1492992*t by omega,
        show 27*(106911+442368*t)+20=2886617+11943936*t by omega,
        path3L,path3R]
theorem path4L (t : Nat) : iter 7 (858485+1492992*t)=181088+314928*t := by
  have S0 : F (858485+1492992*t)=1287728+2239488*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (1287728+2239488*t)=643864+1119744*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (643864+1119744*t)=321932+559872*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (321932+559872*t)=160966+279936*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (160966+279936*t)=80483+139968*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (80483+139968*t)=120725+209952*t := by unfold F; rw [if_neg (by omega)]; omega
  have S6 : F (120725+209952*t)=181088+314928*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6]
theorem path4R (t : Nat) : iter 10 (6867929+11943936*t)=181088+314928*t := by
  have S0 : F (6867929+11943936*t)=10301894+17915904*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (10301894+17915904*t)=5150947+8957952*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (5150947+8957952*t)=7726421+13436928*t := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (7726421+13436928*t)=11589632+20155392*t := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (11589632+20155392*t)=5794816+10077696*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (5794816+10077696*t)=2897408+5038848*t := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (2897408+5038848*t)=1448704+2519424*t := by unfold F; rw [if_pos (by omega)]; omega
  have S7 : F (1448704+2519424*t)=724352+1259712*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (724352+1259712*t)=362176+629856*t := by unfold F; rw [if_pos (by omega)]; omega
  have S9 : F (362176+629856*t)=181088+314928*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9]
theorem row4 (t : Nat) : Source (31795+55296*t) := by
  refine ⟨254367+442368*t,7,10,by omega,?_,?_⟩
  · have W : wt (254367+442368*t) sectors=1 := by
      apply weightOne
      · omega
      · omega
      · rw [show (254367+442368*t)%2048=415 by omega]
        decide +kernel
    have L := origin (31795+55296*t) (by omega)
    have P := Nat.mul_le_mul_right (2*(31795+55296*t)+1) L
    unfold R
    rw [W]
    omega
  · unfold Y
    rw [show 27*(31795+55296*t)+20=858485+1492992*t by omega,
        show 27*(254367+442368*t)+20=6867929+11943936*t by omega,
        path4L,path4R]
theorem path5L (t : Nat) : iter 9 (1356149+1492992*t)=71516+78732*t := by
  have S0 : F (1356149+1492992*t)=2034224+2239488*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (2034224+2239488*t)=1017112+1119744*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (1017112+1119744*t)=508556+559872*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (508556+559872*t)=254278+279936*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (254278+279936*t)=127139+139968*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (127139+139968*t)=190709+209952*t := by unfold F; rw [if_neg (by omega)]; omega
  have S6 : F (190709+209952*t)=286064+314928*t := by unfold F; rw [if_neg (by omega)]; omega
  have S7 : F (286064+314928*t)=143032+157464*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (143032+157464*t)=71516+78732*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8]
theorem path5R (t : Nat) : iter 14 (43396661+47775744*t)=71516+78732*t := by
  have S0 : F (43396661+47775744*t)=65094992+71663616*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (65094992+71663616*t)=32547496+35831808*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (32547496+35831808*t)=16273748+17915904*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (16273748+17915904*t)=8136874+8957952*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (8136874+8957952*t)=4068437+4478976*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (4068437+4478976*t)=6102656+6718464*t := by unfold F; rw [if_neg (by omega)]; omega
  have S6 : F (6102656+6718464*t)=3051328+3359232*t := by unfold F; rw [if_pos (by omega)]; omega
  have S7 : F (3051328+3359232*t)=1525664+1679616*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (1525664+1679616*t)=762832+839808*t := by unfold F; rw [if_pos (by omega)]; omega
  have S9 : F (762832+839808*t)=381416+419904*t := by unfold F; rw [if_pos (by omega)]; omega
  have S10 : F (381416+419904*t)=190708+209952*t := by unfold F; rw [if_pos (by omega)]; omega
  have S11 : F (190708+209952*t)=95354+104976*t := by unfold F; rw [if_pos (by omega)]; omega
  have S12 : F (95354+104976*t)=47677+52488*t := by unfold F; rw [if_pos (by omega)]; omega
  have S13 : F (47677+52488*t)=71516+78732*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9,S10,S11,S12,S13]
theorem row5 (t : Nat) : Source (50227+55296*t) := by
  refine ⟨1607283+1769472*t,9,14,by omega,?_,?_⟩
  · have W : wt (1607283+1769472*t) sectors=1 := by
      apply weightOne
      · omega
      · omega
      · rw [show (1607283+1769472*t)%2048=1651 by omega]
        decide +kernel
    have L := origin (50227+55296*t) (by omega)
    have P := Nat.mul_le_mul_right (2*(50227+55296*t)+1) L
    unfold R
    rw [W]
    omega
  · unfold Y
    rw [show 27*(50227+55296*t)+20=1356149+1492992*t by omega,
        show 27*(1607283+1769472*t)+20=43396661+47775744*t by omega,
        path5L,path5R]
theorem path6L (t : Nat) : iter 9 (139637+497664*t)=7364+26244*t := by
  have S0 : F (139637+497664*t)=209456+746496*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (209456+746496*t)=104728+373248*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (104728+373248*t)=52364+186624*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (52364+186624*t)=26182+93312*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (26182+93312*t)=13091+46656*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (13091+46656*t)=19637+69984*t := by unfold F; rw [if_neg (by omega)]; omega
  have S6 : F (19637+69984*t)=29456+104976*t := by unfold F; rw [if_neg (by omega)]; omega
  have S7 : F (29456+104976*t)=14728+52488*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (14728+52488*t)=7364+26244*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8]
theorem path6R (t : Nat) : iter 16 (5956949+21233664*t)=7364+26244*t := by
  have S0 : F (5956949+21233664*t)=8935424+31850496*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (8935424+31850496*t)=4467712+15925248*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (4467712+15925248*t)=2233856+7962624*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (2233856+7962624*t)=1116928+3981312*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (1116928+3981312*t)=558464+1990656*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (558464+1990656*t)=279232+995328*t := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (279232+995328*t)=139616+497664*t := by unfold F; rw [if_pos (by omega)]; omega
  have S7 : F (139616+497664*t)=69808+248832*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (69808+248832*t)=34904+124416*t := by unfold F; rw [if_pos (by omega)]; omega
  have S9 : F (34904+124416*t)=17452+62208*t := by unfold F; rw [if_pos (by omega)]; omega
  have S10 : F (17452+62208*t)=8726+31104*t := by unfold F; rw [if_pos (by omega)]; omega
  have S11 : F (8726+31104*t)=4363+15552*t := by unfold F; rw [if_pos (by omega)]; omega
  have S12 : F (4363+15552*t)=6545+23328*t := by unfold F; rw [if_neg (by omega)]; omega
  have S13 : F (6545+23328*t)=9818+34992*t := by unfold F; rw [if_neg (by omega)]; omega
  have S14 : F (9818+34992*t)=4909+17496*t := by unfold F; rw [if_pos (by omega)]; omega
  have S15 : F (4909+17496*t)=7364+26244*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9,S10,S11,S12,S13,S14,S15]
theorem row6 (t : Nat) : Source (5171+18432*t) := by
  refine ⟨220627+786432*t,9,16,by omega,?_,?_⟩
  · have W : wt (220627+786432*t) sectors=1 := by
      apply weightOne
      · omega
      · omega
      · rw [show (220627+786432*t)%2048=1491 by omega]
        decide +kernel
    have L := origin (5171+18432*t) (by omega)
    have P := Nat.mul_le_mul_right (2*(5171+18432*t)+1) L
    unfold R
    rw [W]
    omega
  · unfold Y
    rw [show 27*(5171+18432*t)+20=139637+497664*t by omega,
        show 27*(220627+786432*t)+20=5956949+21233664*t by omega,
        path6L,path6R]
theorem path7L (t : Nat) : iter 9 (471413+497664*t)=24860+26244*t := by
  have S0 : F (471413+497664*t)=707120+746496*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (707120+746496*t)=353560+373248*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (353560+373248*t)=176780+186624*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (176780+186624*t)=88390+93312*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (88390+93312*t)=44195+46656*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (44195+46656*t)=66293+69984*t := by unfold F; rw [if_neg (by omega)]; omega
  have S6 : F (66293+69984*t)=99440+104976*t := by unfold F; rw [if_neg (by omega)]; omega
  have S7 : F (99440+104976*t)=49720+52488*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (49720+52488*t)=24860+26244*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8]
theorem path7R (t : Nat) : iter 14 (5028365+5308416*t)=24860+26244*t := by
  have S0 : F (5028365+5308416*t)=7542548+7962624*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (7542548+7962624*t)=3771274+3981312*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (3771274+3981312*t)=1885637+1990656*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (1885637+1990656*t)=2828456+2985984*t := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (2828456+2985984*t)=1414228+1492992*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (1414228+1492992*t)=707114+746496*t := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (707114+746496*t)=353557+373248*t := by unfold F; rw [if_pos (by omega)]; omega
  have S7 : F (353557+373248*t)=530336+559872*t := by unfold F; rw [if_neg (by omega)]; omega
  have S8 : F (530336+559872*t)=265168+279936*t := by unfold F; rw [if_pos (by omega)]; omega
  have S9 : F (265168+279936*t)=132584+139968*t := by unfold F; rw [if_pos (by omega)]; omega
  have S10 : F (132584+139968*t)=66292+69984*t := by unfold F; rw [if_pos (by omega)]; omega
  have S11 : F (66292+69984*t)=33146+34992*t := by unfold F; rw [if_pos (by omega)]; omega
  have S12 : F (33146+34992*t)=16573+17496*t := by unfold F; rw [if_pos (by omega)]; omega
  have S13 : F (16573+17496*t)=24860+26244*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9,S10,S11,S12,S13]
theorem row7 (t : Nat) : Source (17459+18432*t) := by
  refine ⟨186235+196608*t,9,14,by omega,?_,?_⟩
  · have W : wt (186235+196608*t) sectors=1 := by
      apply weightOne
      · omega
      · omega
      · rw [show (186235+196608*t)%2048=1915 by omega]
        decide +kernel
    have L := origin (17459+18432*t) (by omega)
    have P := Nat.mul_le_mul_right (2*(17459+18432*t)+1) L
    unfold R
    rw [W]
    omega
  · unfold Y
    rw [show 27*(17459+18432*t)+20=471413+497664*t by omega,
        show 27*(186235+196608*t)+20=5028365+5308416*t by omega,
        path7L,path7R]
theorem path8L (t : Nat) : iter 9 (803189+1492992*t)=42356+78732*t := by
  have S0 : F (803189+1492992*t)=1204784+2239488*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (1204784+2239488*t)=602392+1119744*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (602392+1119744*t)=301196+559872*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (301196+559872*t)=150598+279936*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (150598+279936*t)=75299+139968*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (75299+139968*t)=112949+209952*t := by unfold F; rw [if_neg (by omega)]; omega
  have S6 : F (112949+209952*t)=169424+314928*t := by unfold F; rw [if_neg (by omega)]; omega
  have S7 : F (169424+314928*t)=84712+157464*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (84712+157464*t)=42356+78732*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8]
theorem path8R (t : Nat) : iter 14 (8567309+15925248*t)=42356+78732*t := by
  have S0 : F (8567309+15925248*t)=12850964+23887872*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (12850964+23887872*t)=6425482+11943936*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (6425482+11943936*t)=3212741+5971968*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (3212741+5971968*t)=4819112+8957952*t := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (4819112+8957952*t)=2409556+4478976*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (2409556+4478976*t)=1204778+2239488*t := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (1204778+2239488*t)=602389+1119744*t := by unfold F; rw [if_pos (by omega)]; omega
  have S7 : F (602389+1119744*t)=903584+1679616*t := by unfold F; rw [if_neg (by omega)]; omega
  have S8 : F (903584+1679616*t)=451792+839808*t := by unfold F; rw [if_pos (by omega)]; omega
  have S9 : F (451792+839808*t)=225896+419904*t := by unfold F; rw [if_pos (by omega)]; omega
  have S10 : F (225896+419904*t)=112948+209952*t := by unfold F; rw [if_pos (by omega)]; omega
  have S11 : F (112948+209952*t)=56474+104976*t := by unfold F; rw [if_pos (by omega)]; omega
  have S12 : F (56474+104976*t)=28237+52488*t := by unfold F; rw [if_pos (by omega)]; omega
  have S13 : F (28237+52488*t)=42356+78732*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9,S10,S11,S12,S13]
theorem row8 (t : Nat) : Source (29747+55296*t) := by
  refine ⟨317307+589824*t,9,14,by omega,?_,?_⟩
  · have W : wt (317307+589824*t) sectors=1 := by
      apply weightOne
      · omega
      · omega
      · rw [show (317307+589824*t)%2048=1915 by omega]
        decide +kernel
    have L := origin (29747+55296*t) (by omega)
    have P := Nat.mul_le_mul_right (2*(29747+55296*t)+1) L
    unfold R
    rw [W]
    omega
  · unfold Y
    rw [show 27*(29747+55296*t)+20=803189+1492992*t by omega,
        show 27*(317307+589824*t)+20=8567309+15925248*t by omega,
        path8L,path8R]
theorem path9L (t : Nat) : iter 9 (1300853+1492992*t)=68600+78732*t := by
  have S0 : F (1300853+1492992*t)=1951280+2239488*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (1951280+2239488*t)=975640+1119744*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (975640+1119744*t)=487820+559872*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (487820+559872*t)=243910+279936*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (243910+279936*t)=121955+139968*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (121955+139968*t)=182933+209952*t := by unfold F; rw [if_neg (by omega)]; omega
  have S6 : F (182933+209952*t)=274400+314928*t := by unfold F; rw [if_neg (by omega)]; omega
  have S7 : F (274400+314928*t)=137200+157464*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (137200+157464*t)=68600+78732*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8]
theorem path9R (t : Nat) : iter 14 (13875725+15925248*t)=68600+78732*t := by
  have S0 : F (13875725+15925248*t)=20813588+23887872*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (20813588+23887872*t)=10406794+11943936*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (10406794+11943936*t)=5203397+5971968*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (5203397+5971968*t)=7805096+8957952*t := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (7805096+8957952*t)=3902548+4478976*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (3902548+4478976*t)=1951274+2239488*t := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (1951274+2239488*t)=975637+1119744*t := by unfold F; rw [if_pos (by omega)]; omega
  have S7 : F (975637+1119744*t)=1463456+1679616*t := by unfold F; rw [if_neg (by omega)]; omega
  have S8 : F (1463456+1679616*t)=731728+839808*t := by unfold F; rw [if_pos (by omega)]; omega
  have S9 : F (731728+839808*t)=365864+419904*t := by unfold F; rw [if_pos (by omega)]; omega
  have S10 : F (365864+419904*t)=182932+209952*t := by unfold F; rw [if_pos (by omega)]; omega
  have S11 : F (182932+209952*t)=91466+104976*t := by unfold F; rw [if_pos (by omega)]; omega
  have S12 : F (91466+104976*t)=45733+52488*t := by unfold F; rw [if_pos (by omega)]; omega
  have S13 : F (45733+52488*t)=68600+78732*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9,S10,S11,S12,S13]
theorem row9 (t : Nat) : Source (48179+55296*t) := by
  refine ⟨513915+589824*t,9,14,by omega,?_,?_⟩
  · have W : wt (513915+589824*t) sectors=1 := by
      apply weightOne
      · omega
      · omega
      · rw [show (513915+589824*t)%2048=1915 by omega]
        decide +kernel
    have L := origin (48179+55296*t) (by omega)
    have P := Nat.mul_le_mul_right (2*(48179+55296*t)+1) L
    unfold R
    rw [W]
    omega
  · unfold Y
    rw [show 27*(48179+55296*t)+20=1300853+1492992*t by omega,
        show 27*(513915+589824*t)+20=13875725+15925248*t by omega,
        path9L,path9R]
theorem path10L (t : Nat) : iter 0 (305525+4478976*t)=305525+4478976*t := by
  rfl
theorem path10R (t : Nat) : iter 9 (5793653+84934656*t)=305525+4478976*t := by
  have S0 : F (5793653+84934656*t)=8690480+127401984*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (8690480+127401984*t)=4345240+63700992*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (4345240+63700992*t)=2172620+31850496*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (2172620+31850496*t)=1086310+15925248*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (1086310+15925248*t)=543155+7962624*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (543155+7962624*t)=814733+11943936*t := by unfold F; rw [if_neg (by omega)]; omega
  have S6 : F (814733+11943936*t)=1222100+17915904*t := by unfold F; rw [if_neg (by omega)]; omega
  have S7 : F (1222100+17915904*t)=611050+8957952*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (611050+8957952*t)=305525+4478976*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8]
theorem row10 (t : Nat) : Source (11315+165888*t) := by
  refine ⟨214579+3145728*t,0,9,by omega,?_,?_⟩
  · have W : wt (214579+3145728*t) sectors=1 := by
      apply weightOne
      · omega
      · omega
      · rw [show (214579+3145728*t)%2048=1587 by omega]
        decide +kernel
    have L := origin (11315+165888*t) (by omega)
    have P := Nat.mul_le_mul_right (2*(11315+165888*t)+1) L
    unfold R
    rw [W]
    omega
  · unfold Y
    rw [show 27*(11315+165888*t)+20=305525+4478976*t by omega,
        show 27*(214579+3145728*t)+20=5793653+84934656*t by omega,
        path10L,path10R]
theorem path11L (t : Nat) : iter 9 (1798517+4478976*t)=94844+236196*t := by
  have S0 : F (1798517+4478976*t)=2697776+6718464*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (2697776+6718464*t)=1348888+3359232*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (1348888+3359232*t)=674444+1679616*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (674444+1679616*t)=337222+839808*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (337222+839808*t)=168611+419904*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (168611+419904*t)=252917+629856*t := by unfold F; rw [if_neg (by omega)]; omega
  have S6 : F (252917+629856*t)=379376+944784*t := by unfold F; rw [if_neg (by omega)]; omega
  have S7 : F (379376+944784*t)=189688+472392*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (189688+472392*t)=94844+236196*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8]
theorem path11R (t : Nat) : iter 14 (19184141+47775744*t)=94844+236196*t := by
  have S0 : F (19184141+47775744*t)=28776212+71663616*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (28776212+71663616*t)=14388106+35831808*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (14388106+35831808*t)=7194053+17915904*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (7194053+17915904*t)=10791080+26873856*t := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (10791080+26873856*t)=5395540+13436928*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (5395540+13436928*t)=2697770+6718464*t := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (2697770+6718464*t)=1348885+3359232*t := by unfold F; rw [if_pos (by omega)]; omega
  have S7 : F (1348885+3359232*t)=2023328+5038848*t := by unfold F; rw [if_neg (by omega)]; omega
  have S8 : F (2023328+5038848*t)=1011664+2519424*t := by unfold F; rw [if_pos (by omega)]; omega
  have S9 : F (1011664+2519424*t)=505832+1259712*t := by unfold F; rw [if_pos (by omega)]; omega
  have S10 : F (505832+1259712*t)=252916+629856*t := by unfold F; rw [if_pos (by omega)]; omega
  have S11 : F (252916+629856*t)=126458+314928*t := by unfold F; rw [if_pos (by omega)]; omega
  have S12 : F (126458+314928*t)=63229+157464*t := by unfold F; rw [if_pos (by omega)]; omega
  have S13 : F (63229+157464*t)=94844+236196*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9,S10,S11,S12,S13]
theorem row11 (t : Nat) : Source (66611+165888*t) := by
  refine ⟨710523+1769472*t,9,14,by omega,?_,?_⟩
  · have W : wt (710523+1769472*t) sectors=1 := by
      apply weightOne
      · omega
      · omega
      · rw [show (710523+1769472*t)%2048=1915 by omega]
        decide +kernel
    have L := origin (66611+165888*t) (by omega)
    have P := Nat.mul_le_mul_right (2*(66611+165888*t)+1) L
    unfold R
    rw [W]
    omega
  · unfold Y
    rw [show 27*(66611+165888*t)+20=1798517+4478976*t by omega,
        show 27*(710523+1769472*t)+20=19184141+47775744*t by omega,
        path11L,path11R]
theorem path12L (t : Nat) : iter 9 (3291509+4478976*t)=173576+236196*t := by
  have S0 : F (3291509+4478976*t)=4937264+6718464*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (4937264+6718464*t)=2468632+3359232*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (2468632+3359232*t)=1234316+1679616*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (1234316+1679616*t)=617158+839808*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (617158+839808*t)=308579+419904*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (308579+419904*t)=462869+629856*t := by unfold F; rw [if_neg (by omega)]; omega
  have S6 : F (462869+629856*t)=694304+944784*t := by unfold F; rw [if_neg (by omega)]; omega
  have S7 : F (694304+944784*t)=347152+472392*t := by unfold F; rw [if_pos (by omega)]; omega
  have S8 : F (347152+472392*t)=173576+236196*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8]
theorem path12R (t : Nat) : iter 14 (35109389+47775744*t)=173576+236196*t := by
  have S0 : F (35109389+47775744*t)=52664084+71663616*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (52664084+71663616*t)=26332042+35831808*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (26332042+35831808*t)=13166021+17915904*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (13166021+17915904*t)=19749032+26873856*t := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (19749032+26873856*t)=9874516+13436928*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (9874516+13436928*t)=4937258+6718464*t := by unfold F; rw [if_pos (by omega)]; omega
  have S6 : F (4937258+6718464*t)=2468629+3359232*t := by unfold F; rw [if_pos (by omega)]; omega
  have S7 : F (2468629+3359232*t)=3702944+5038848*t := by unfold F; rw [if_neg (by omega)]; omega
  have S8 : F (3702944+5038848*t)=1851472+2519424*t := by unfold F; rw [if_pos (by omega)]; omega
  have S9 : F (1851472+2519424*t)=925736+1259712*t := by unfold F; rw [if_pos (by omega)]; omega
  have S10 : F (925736+1259712*t)=462868+629856*t := by unfold F; rw [if_pos (by omega)]; omega
  have S11 : F (462868+629856*t)=231434+314928*t := by unfold F; rw [if_pos (by omega)]; omega
  have S12 : F (231434+314928*t)=115717+157464*t := by unfold F; rw [if_pos (by omega)]; omega
  have S13 : F (115717+157464*t)=173576+236196*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5,S6,S7,S8,S9,S10,S11,S12,S13]
theorem row12 (t : Nat) : Source (121907+165888*t) := by
  refine ⟨1300347+1769472*t,9,14,by omega,?_,?_⟩
  · have W : wt (1300347+1769472*t) sectors=1 := by
      apply weightOne
      · omega
      · omega
      · rw [show (1300347+1769472*t)%2048=1915 by omega]
        decide +kernel
    have L := origin (121907+165888*t) (by omega)
    have P := Nat.mul_le_mul_right (2*(121907+165888*t)+1) L
    unfold R
    rw [W]
    omega
  · unfold Y
    rw [show 27*(121907+165888*t)+20=3291509+4478976*t by omega,
        show 27*(1300347+1769472*t)+20=35109389+47775744*t by omega,
        path12L,path12R]
theorem cover1075 (q : Nat) :
    q%3=1 ∨
    q%9=0 ∨
    q%9=3 ∨
    q%27=6 ∨
    q%27=15 ∨
    q%27=24 ∨
    q%9=2 ∨
    q%9=8 ∨
    q%27=14 ∨
    q%27=23 ∨
    q%81=5 ∨
    q%81=32 ∨
    q%81=59 := by
  have residues : ∀ x : Fin 81,
    x.val%3=1 ∨
    x.val%9=0 ∨
    x.val%9=3 ∨
    x.val%27=6 ∨
    x.val%27=15 ∨
    x.val%27=24 ∨
    x.val%9=2 ∨
    x.val%9=8 ∨
    x.val%27=14 ∨
    x.val%27=23 ∨
    x.val%81=5 ∨
    x.val%81=32 ∨
    x.val%81=59 := by
    decide +kernel
  have h := residues ⟨q%81, Nat.mod_lt _ (by decide)⟩
  change (q%81)%3=1 ∨
    (q%81)%9=0 ∨
    (q%81)%9=3 ∨
    (q%81)%27=6 ∨
    (q%81)%27=15 ∨
    (q%81)%27=24 ∨
    (q%81)%9=2 ∨
    (q%81)%9=8 ∨
    (q%81)%27=14 ∨
    (q%81)%27=23 ∨
    (q%81)%81=5 ∨
    (q%81)%81=32 ∨
    (q%81)%81=59 at h
  rw [Nat.mod_mod_of_dvd q (show 3 ∣ 81 by decide),
      Nat.mod_mod_of_dvd q (show 9 ∣ 81 by decide),
      Nat.mod_mod_of_dvd q (show 27 ∣ 81 by decide),
      Nat.mod_mod_of_dvd q (show 81 ∣ 81 by decide)] at h
  exact h

theorem all1075 (q : Nat) : Source (1075+2048*q) := by
  rcases cover1075 q with h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [show 1075+2048*q=3123+6144*(q/3) by omega]
    exact row0 (q/3)
  · rw [show 1075+2048*q=1075+18432*(q/9) by omega]
    exact row1 (q/9)
  · rw [show 1075+2048*q=7219+18432*(q/9) by omega]
    exact row2 (q/9)
  · rw [show 1075+2048*q=13363+55296*(q/27) by omega]
    exact row3 (q/27)
  · rw [show 1075+2048*q=31795+55296*(q/27) by omega]
    exact row4 (q/27)
  · rw [show 1075+2048*q=50227+55296*(q/27) by omega]
    exact row5 (q/27)
  · rw [show 1075+2048*q=5171+18432*(q/9) by omega]
    exact row6 (q/9)
  · rw [show 1075+2048*q=17459+18432*(q/9) by omega]
    exact row7 (q/9)
  · rw [show 1075+2048*q=29747+55296*(q/27) by omega]
    exact row8 (q/27)
  · rw [show 1075+2048*q=48179+55296*(q/27) by omega]
    exact row9 (q/27)
  · rw [show 1075+2048*q=11315+165888*(q/81) by omega]
    exact row10 (q/81)
  · rw [show 1075+2048*q=66611+165888*(q/81) by omega]
    exact row11 (q/81)
  · rw [show 1075+2048*q=121907+165888*(q/81) by omega]
    exact row12 (q/81)
end MinYWeight1075Bank
