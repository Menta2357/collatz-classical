import NexoCommonReverse9V1
namespace Positive2Physical
open CommonReverse9
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def source (j u : Nat) := j+2^30*u
theorem downX0 (u : Nat) : F (563+3221225472*u)=845+4831838208*u := by
  unfold F
  rw [if_neg (by omega : (563+3221225472*u)%2 ≠ 0)]
  omega
theorem downX1 (u : Nat) : F (845+4831838208*u)=1268+7247757312*u := by
  unfold F
  rw [if_neg (by omega : (845+4831838208*u)%2 ≠ 0)]
  omega
theorem downX2 (u : Nat) : F (1268+7247757312*u)=634+3623878656*u := by
  unfold F
  rw [if_pos (by omega : (1268+7247757312*u)%2 = 0)]
  omega
theorem downX3 (u : Nat) : F (634+3623878656*u)=317+1811939328*u := by
  unfold F
  rw [if_pos (by omega : (634+3623878656*u)%2 = 0)]
  omega
theorem downX4 (u : Nat) : F (317+1811939328*u)=476+2717908992*u := by
  unfold F
  rw [if_neg (by omega : (317+1811939328*u)%2 ≠ 0)]
  omega
theorem downX5 (u : Nat) : F (476+2717908992*u)=238+1358954496*u := by
  unfold F
  rw [if_pos (by omega : (476+2717908992*u)%2 = 0)]
  omega
theorem downX6 (u : Nat) : F (238+1358954496*u)=119+679477248*u := by
  unfold F
  rw [if_pos (by omega : (238+1358954496*u)%2 = 0)]
  omega
theorem downX7 (u : Nat) : F (119+679477248*u)=179+1019215872*u := by
  unfold F
  rw [if_neg (by omega : (119+679477248*u)%2 ≠ 0)]
  omega
theorem downX8 (u : Nat) : F (179+1019215872*u)=269+1528823808*u := by
  unfold F
  rw [if_neg (by omega : (179+1019215872*u)%2 ≠ 0)]
  omega
theorem downX9 (u : Nat) : F (269+1528823808*u)=404+2293235712*u := by
  unfold F
  rw [if_neg (by omega : (269+1528823808*u)%2 ≠ 0)]
  omega
theorem downX10 (u : Nat) : F (404+2293235712*u)=202+1146617856*u := by
  unfold F
  rw [if_pos (by omega : (404+2293235712*u)%2 = 0)]
  omega
theorem downX11 (u : Nat) : F (202+1146617856*u)=101+573308928*u := by
  unfold F
  rw [if_pos (by omega : (202+1146617856*u)%2 = 0)]
  omega
theorem downX12 (u : Nat) : F (101+573308928*u)=152+859963392*u := by
  unfold F
  rw [if_neg (by omega : (101+573308928*u)%2 ≠ 0)]
  omega
theorem downX13 (u : Nat) : F (152+859963392*u)=76+429981696*u := by
  unfold F
  rw [if_pos (by omega : (152+859963392*u)%2 = 0)]
  omega
theorem downX14 (u : Nat) : F (76+429981696*u)=38+214990848*u := by
  unfold F
  rw [if_pos (by omega : (76+429981696*u)%2 = 0)]
  omega
theorem downX15 (u : Nat) : F (38+214990848*u)=19+107495424*u := by
  unfold F
  rw [if_pos (by omega : (38+214990848*u)%2 = 0)]
  omega
theorem downX16 (u : Nat) : F (19+107495424*u)=29+161243136*u := by
  unfold F
  rw [if_neg (by omega : (19+107495424*u)%2 ≠ 0)]
  omega
theorem downX17 (u : Nat) : F (29+161243136*u)=44+241864704*u := by
  unfold F
  rw [if_neg (by omega : (29+161243136*u)%2 ≠ 0)]
  omega
theorem downX18 (u : Nat) : F (44+241864704*u)=22+120932352*u := by
  unfold F
  rw [if_pos (by omega : (44+241864704*u)%2 = 0)]
  omega
theorem downX19 (u : Nat) : F (22+120932352*u)=11+60466176*u := by
  unfold F
  rw [if_pos (by omega : (22+120932352*u)%2 = 0)]
  omega
theorem downX20 (u : Nat) : F (11+60466176*u)=17+90699264*u := by
  unfold F
  rw [if_neg (by omega : (11+60466176*u)%2 ≠ 0)]
  omega
theorem downX21 (u : Nat) : F (17+90699264*u)=26+136048896*u := by
  unfold F
  rw [if_neg (by omega : (17+90699264*u)%2 ≠ 0)]
  omega
theorem downX22 (u : Nat) : F (26+136048896*u)=13+68024448*u := by
  unfold F
  rw [if_pos (by omega : (26+136048896*u)%2 = 0)]
  omega
theorem downX23 (u : Nat) : F (13+68024448*u)=20+102036672*u := by
  unfold F
  rw [if_neg (by omega : (13+68024448*u)%2 ≠ 0)]
  omega
theorem downX24 (u : Nat) : F (20+102036672*u)=10+51018336*u := by
  unfold F
  rw [if_pos (by omega : (20+102036672*u)%2 = 0)]
  omega
theorem downX25 (u : Nat) : F (10+51018336*u)=5+25509168*u := by
  unfold F
  rw [if_pos (by omega : (10+51018336*u)%2 = 0)]
  omega
theorem downX26 (u : Nat) : F (5+25509168*u)=8+38263752*u := by
  unfold F
  rw [if_neg (by omega : (5+25509168*u)%2 ≠ 0)]
  omega
theorem downX27 (u : Nat) : F (8+38263752*u)=4+19131876*u := by
  unfold F
  rw [if_pos (by omega : (8+38263752*u)%2 = 0)]
  omega
theorem downX28 (u : Nat) : F (4+19131876*u)=2+9565938*u := by
  unfold F
  rw [if_pos (by omega : (4+19131876*u)%2 = 0)]
  omega
theorem downX (u : Nat) : iter 29 (3*source 187 u+2)=2+9565938*u := by
  rw [show 3*source 187 u+2=563+3221225472*u by unfold source; omega]
  simp only [iter,downX0,downX1,downX2,downX3,downX4,downX5,downX6,downX7,downX8,downX9,downX10,downX11,downX12,downX13,downX14,downX15,downX16,downX17,downX18,downX19,downX20,downX21,downX22,downX23,downX24,downX25,downX26,downX27,downX28]
theorem downY0 (u : Nat) : F (5069+28991029248*u)=7604+43486543872*u := by
  unfold F
  rw [if_neg (by omega : (5069+28991029248*u)%2 ≠ 0)]
  omega
theorem downY1 (u : Nat) : F (7604+43486543872*u)=3802+21743271936*u := by
  unfold F
  rw [if_pos (by omega : (7604+43486543872*u)%2 = 0)]
  omega
theorem downY2 (u : Nat) : F (3802+21743271936*u)=1901+10871635968*u := by
  unfold F
  rw [if_pos (by omega : (3802+21743271936*u)%2 = 0)]
  omega
theorem downY3 (u : Nat) : F (1901+10871635968*u)=2852+16307453952*u := by
  unfold F
  rw [if_neg (by omega : (1901+10871635968*u)%2 ≠ 0)]
  omega
theorem downY4 (u : Nat) : F (2852+16307453952*u)=1426+8153726976*u := by
  unfold F
  rw [if_pos (by omega : (2852+16307453952*u)%2 = 0)]
  omega
theorem downY5 (u : Nat) : F (1426+8153726976*u)=713+4076863488*u := by
  unfold F
  rw [if_pos (by omega : (1426+8153726976*u)%2 = 0)]
  omega
theorem downY6 (u : Nat) : F (713+4076863488*u)=1070+6115295232*u := by
  unfold F
  rw [if_neg (by omega : (713+4076863488*u)%2 ≠ 0)]
  omega
theorem downY7 (u : Nat) : F (1070+6115295232*u)=535+3057647616*u := by
  unfold F
  rw [if_pos (by omega : (1070+6115295232*u)%2 = 0)]
  omega
theorem downY8 (u : Nat) : F (535+3057647616*u)=803+4586471424*u := by
  unfold F
  rw [if_neg (by omega : (535+3057647616*u)%2 ≠ 0)]
  omega
theorem downY9 (u : Nat) : F (803+4586471424*u)=1205+6879707136*u := by
  unfold F
  rw [if_neg (by omega : (803+4586471424*u)%2 ≠ 0)]
  omega
theorem downY10 (u : Nat) : F (1205+6879707136*u)=1808+10319560704*u := by
  unfold F
  rw [if_neg (by omega : (1205+6879707136*u)%2 ≠ 0)]
  omega
theorem downY11 (u : Nat) : F (1808+10319560704*u)=904+5159780352*u := by
  unfold F
  rw [if_pos (by omega : (1808+10319560704*u)%2 = 0)]
  omega
theorem downY12 (u : Nat) : F (904+5159780352*u)=452+2579890176*u := by
  unfold F
  rw [if_pos (by omega : (904+5159780352*u)%2 = 0)]
  omega
theorem downY13 (u : Nat) : F (452+2579890176*u)=226+1289945088*u := by
  unfold F
  rw [if_pos (by omega : (452+2579890176*u)%2 = 0)]
  omega
theorem downY14 (u : Nat) : F (226+1289945088*u)=113+644972544*u := by
  unfold F
  rw [if_pos (by omega : (226+1289945088*u)%2 = 0)]
  omega
theorem downY15 (u : Nat) : F (113+644972544*u)=170+967458816*u := by
  unfold F
  rw [if_neg (by omega : (113+644972544*u)%2 ≠ 0)]
  omega
theorem downY16 (u : Nat) : F (170+967458816*u)=85+483729408*u := by
  unfold F
  rw [if_pos (by omega : (170+967458816*u)%2 = 0)]
  omega
theorem downY17 (u : Nat) : F (85+483729408*u)=128+725594112*u := by
  unfold F
  rw [if_neg (by omega : (85+483729408*u)%2 ≠ 0)]
  omega
theorem downY18 (u : Nat) : F (128+725594112*u)=64+362797056*u := by
  unfold F
  rw [if_pos (by omega : (128+725594112*u)%2 = 0)]
  omega
theorem downY19 (u : Nat) : F (64+362797056*u)=32+181398528*u := by
  unfold F
  rw [if_pos (by omega : (64+362797056*u)%2 = 0)]
  omega
theorem downY20 (u : Nat) : F (32+181398528*u)=16+90699264*u := by
  unfold F
  rw [if_pos (by omega : (32+181398528*u)%2 = 0)]
  omega
theorem downY21 (u : Nat) : F (16+90699264*u)=8+45349632*u := by
  unfold F
  rw [if_pos (by omega : (16+90699264*u)%2 = 0)]
  omega
theorem downY22 (u : Nat) : F (8+45349632*u)=4+22674816*u := by
  unfold F
  rw [if_pos (by omega : (8+45349632*u)%2 = 0)]
  omega
theorem downY23 (u : Nat) : F (4+22674816*u)=2+11337408*u := by
  unfold F
  rw [if_pos (by omega : (4+22674816*u)%2 = 0)]
  omega
theorem downY (u : Nat) : iter 24 (27*source 187 u+20)=2+11337408*u := by
  rw [show 27*source 187 u+20=5069+28991029248*u by unfold source; omega]
  simp only [iter,downY0,downY1,downY2,downY3,downY4,downY5,downY6,downY7,downY8,downY9,downY10,downY11,downY12,downY13,downY14,downY15,downY16,downY17,downY18,downY19,downY20,downY21,downY22,downY23]
theorem upX0 (u : Nat) : F (407+3221225472*u)=611+4831838208*u := by
  unfold F
  rw [if_neg (by omega : (407+3221225472*u)%2 ≠ 0)]
  omega
theorem upX1 (u : Nat) : F (611+4831838208*u)=917+7247757312*u := by
  unfold F
  rw [if_neg (by omega : (611+4831838208*u)%2 ≠ 0)]
  omega
theorem upX2 (u : Nat) : F (917+7247757312*u)=1376+10871635968*u := by
  unfold F
  rw [if_neg (by omega : (917+7247757312*u)%2 ≠ 0)]
  omega
theorem upX3 (u : Nat) : F (1376+10871635968*u)=688+5435817984*u := by
  unfold F
  rw [if_pos (by omega : (1376+10871635968*u)%2 = 0)]
  omega
theorem upX4 (u : Nat) : F (688+5435817984*u)=344+2717908992*u := by
  unfold F
  rw [if_pos (by omega : (688+5435817984*u)%2 = 0)]
  omega
theorem upX5 (u : Nat) : F (344+2717908992*u)=172+1358954496*u := by
  unfold F
  rw [if_pos (by omega : (344+2717908992*u)%2 = 0)]
  omega
theorem upX6 (u : Nat) : F (172+1358954496*u)=86+679477248*u := by
  unfold F
  rw [if_pos (by omega : (172+1358954496*u)%2 = 0)]
  omega
theorem upX7 (u : Nat) : F (86+679477248*u)=43+339738624*u := by
  unfold F
  rw [if_pos (by omega : (86+679477248*u)%2 = 0)]
  omega
theorem upX8 (u : Nat) : F (43+339738624*u)=65+509607936*u := by
  unfold F
  rw [if_neg (by omega : (43+339738624*u)%2 ≠ 0)]
  omega
theorem upX9 (u : Nat) : F (65+509607936*u)=98+764411904*u := by
  unfold F
  rw [if_neg (by omega : (65+509607936*u)%2 ≠ 0)]
  omega
theorem upX10 (u : Nat) : F (98+764411904*u)=49+382205952*u := by
  unfold F
  rw [if_pos (by omega : (98+764411904*u)%2 = 0)]
  omega
theorem upX11 (u : Nat) : F (49+382205952*u)=74+573308928*u := by
  unfold F
  rw [if_neg (by omega : (49+382205952*u)%2 ≠ 0)]
  omega
theorem upX12 (u : Nat) : F (74+573308928*u)=37+286654464*u := by
  unfold F
  rw [if_pos (by omega : (74+573308928*u)%2 = 0)]
  omega
theorem upX13 (u : Nat) : F (37+286654464*u)=56+429981696*u := by
  unfold F
  rw [if_neg (by omega : (37+286654464*u)%2 ≠ 0)]
  omega
theorem upX14 (u : Nat) : F (56+429981696*u)=28+214990848*u := by
  unfold F
  rw [if_pos (by omega : (56+429981696*u)%2 = 0)]
  omega
theorem upX15 (u : Nat) : F (28+214990848*u)=14+107495424*u := by
  unfold F
  rw [if_pos (by omega : (28+214990848*u)%2 = 0)]
  omega
theorem upX16 (u : Nat) : F (14+107495424*u)=7+53747712*u := by
  unfold F
  rw [if_pos (by omega : (14+107495424*u)%2 = 0)]
  omega
theorem upX17 (u : Nat) : F (7+53747712*u)=11+80621568*u := by
  unfold F
  rw [if_neg (by omega : (7+53747712*u)%2 ≠ 0)]
  omega
theorem upX18 (u : Nat) : F (11+80621568*u)=17+120932352*u := by
  unfold F
  rw [if_neg (by omega : (11+80621568*u)%2 ≠ 0)]
  omega
theorem upX19 (u : Nat) : F (17+120932352*u)=26+181398528*u := by
  unfold F
  rw [if_neg (by omega : (17+120932352*u)%2 ≠ 0)]
  omega
theorem upX20 (u : Nat) : F (26+181398528*u)=13+90699264*u := by
  unfold F
  rw [if_pos (by omega : (26+181398528*u)%2 = 0)]
  omega
theorem upX21 (u : Nat) : F (13+90699264*u)=20+136048896*u := by
  unfold F
  rw [if_neg (by omega : (13+90699264*u)%2 ≠ 0)]
  omega
theorem upX22 (u : Nat) : F (20+136048896*u)=10+68024448*u := by
  unfold F
  rw [if_pos (by omega : (20+136048896*u)%2 = 0)]
  omega
theorem upX23 (u : Nat) : F (10+68024448*u)=5+34012224*u := by
  unfold F
  rw [if_pos (by omega : (10+68024448*u)%2 = 0)]
  omega
theorem upX24 (u : Nat) : F (5+34012224*u)=8+51018336*u := by
  unfold F
  rw [if_neg (by omega : (5+34012224*u)%2 ≠ 0)]
  omega
theorem upX25 (u : Nat) : F (8+51018336*u)=4+25509168*u := by
  unfold F
  rw [if_pos (by omega : (8+51018336*u)%2 = 0)]
  omega
theorem upX26 (u : Nat) : F (4+25509168*u)=2+12754584*u := by
  unfold F
  rw [if_pos (by omega : (4+25509168*u)%2 = 0)]
  omega
theorem upX (u : Nat) : iter 27 (3*source 135 u+2)=2+12754584*u := by
  rw [show 3*source 135 u+2=407+3221225472*u by unfold source; omega]
  simp only [iter,upX0,upX1,upX2,upX3,upX4,upX5,upX6,upX7,upX8,upX9,upX10,upX11,upX12,upX13,upX14,upX15,upX16,upX17,upX18,upX19,upX20,upX21,upX22,upX23,upX24,upX25,upX26]
theorem upY0 (u : Nat) : F (3665+28991029248*u)=5498+43486543872*u := by
  unfold F
  rw [if_neg (by omega : (3665+28991029248*u)%2 ≠ 0)]
  omega
theorem upY1 (u : Nat) : F (5498+43486543872*u)=2749+21743271936*u := by
  unfold F
  rw [if_pos (by omega : (5498+43486543872*u)%2 = 0)]
  omega
theorem upY2 (u : Nat) : F (2749+21743271936*u)=4124+32614907904*u := by
  unfold F
  rw [if_neg (by omega : (2749+21743271936*u)%2 ≠ 0)]
  omega
theorem upY3 (u : Nat) : F (4124+32614907904*u)=2062+16307453952*u := by
  unfold F
  rw [if_pos (by omega : (4124+32614907904*u)%2 = 0)]
  omega
theorem upY4 (u : Nat) : F (2062+16307453952*u)=1031+8153726976*u := by
  unfold F
  rw [if_pos (by omega : (2062+16307453952*u)%2 = 0)]
  omega
theorem upY5 (u : Nat) : F (1031+8153726976*u)=1547+12230590464*u := by
  unfold F
  rw [if_neg (by omega : (1031+8153726976*u)%2 ≠ 0)]
  omega
theorem upY6 (u : Nat) : F (1547+12230590464*u)=2321+18345885696*u := by
  unfold F
  rw [if_neg (by omega : (1547+12230590464*u)%2 ≠ 0)]
  omega
theorem upY7 (u : Nat) : F (2321+18345885696*u)=3482+27518828544*u := by
  unfold F
  rw [if_neg (by omega : (2321+18345885696*u)%2 ≠ 0)]
  omega
theorem upY8 (u : Nat) : F (3482+27518828544*u)=1741+13759414272*u := by
  unfold F
  rw [if_pos (by omega : (3482+27518828544*u)%2 = 0)]
  omega
theorem upY9 (u : Nat) : F (1741+13759414272*u)=2612+20639121408*u := by
  unfold F
  rw [if_neg (by omega : (1741+13759414272*u)%2 ≠ 0)]
  omega
theorem upY10 (u : Nat) : F (2612+20639121408*u)=1306+10319560704*u := by
  unfold F
  rw [if_pos (by omega : (2612+20639121408*u)%2 = 0)]
  omega
theorem upY11 (u : Nat) : F (1306+10319560704*u)=653+5159780352*u := by
  unfold F
  rw [if_pos (by omega : (1306+10319560704*u)%2 = 0)]
  omega
theorem upY12 (u : Nat) : F (653+5159780352*u)=980+7739670528*u := by
  unfold F
  rw [if_neg (by omega : (653+5159780352*u)%2 ≠ 0)]
  omega
theorem upY13 (u : Nat) : F (980+7739670528*u)=490+3869835264*u := by
  unfold F
  rw [if_pos (by omega : (980+7739670528*u)%2 = 0)]
  omega
theorem upY14 (u : Nat) : F (490+3869835264*u)=245+1934917632*u := by
  unfold F
  rw [if_pos (by omega : (490+3869835264*u)%2 = 0)]
  omega
theorem upY15 (u : Nat) : F (245+1934917632*u)=368+2902376448*u := by
  unfold F
  rw [if_neg (by omega : (245+1934917632*u)%2 ≠ 0)]
  omega
theorem upY16 (u : Nat) : F (368+2902376448*u)=184+1451188224*u := by
  unfold F
  rw [if_pos (by omega : (368+2902376448*u)%2 = 0)]
  omega
theorem upY17 (u : Nat) : F (184+1451188224*u)=92+725594112*u := by
  unfold F
  rw [if_pos (by omega : (184+1451188224*u)%2 = 0)]
  omega
theorem upY18 (u : Nat) : F (92+725594112*u)=46+362797056*u := by
  unfold F
  rw [if_pos (by omega : (92+725594112*u)%2 = 0)]
  omega
theorem upY19 (u : Nat) : F (46+362797056*u)=23+181398528*u := by
  unfold F
  rw [if_pos (by omega : (46+362797056*u)%2 = 0)]
  omega
theorem upY20 (u : Nat) : F (23+181398528*u)=35+272097792*u := by
  unfold F
  rw [if_neg (by omega : (23+181398528*u)%2 ≠ 0)]
  omega
theorem upY21 (u : Nat) : F (35+272097792*u)=53+408146688*u := by
  unfold F
  rw [if_neg (by omega : (35+272097792*u)%2 ≠ 0)]
  omega
theorem upY22 (u : Nat) : F (53+408146688*u)=80+612220032*u := by
  unfold F
  rw [if_neg (by omega : (53+408146688*u)%2 ≠ 0)]
  omega
theorem upY23 (u : Nat) : F (80+612220032*u)=40+306110016*u := by
  unfold F
  rw [if_pos (by omega : (80+612220032*u)%2 = 0)]
  omega
theorem upY24 (u : Nat) : F (40+306110016*u)=20+153055008*u := by
  unfold F
  rw [if_pos (by omega : (40+306110016*u)%2 = 0)]
  omega
theorem upY25 (u : Nat) : F (20+153055008*u)=10+76527504*u := by
  unfold F
  rw [if_pos (by omega : (20+153055008*u)%2 = 0)]
  omega
theorem upY26 (u : Nat) : F (10+76527504*u)=5+38263752*u := by
  unfold F
  rw [if_pos (by omega : (10+76527504*u)%2 = 0)]
  omega
theorem upY27 (u : Nat) : F (5+38263752*u)=8+57395628*u := by
  unfold F
  rw [if_neg (by omega : (5+38263752*u)%2 ≠ 0)]
  omega
theorem upY28 (u : Nat) : F (8+57395628*u)=4+28697814*u := by
  unfold F
  rw [if_pos (by omega : (8+57395628*u)%2 = 0)]
  omega
theorem upY29 (u : Nat) : F (4+28697814*u)=2+14348907*u := by
  unfold F
  rw [if_pos (by omega : (4+28697814*u)%2 = 0)]
  omega
theorem upY (u : Nat) : iter 30 (27*source 135 u+20)=2+14348907*u := by
  rw [show 27*source 135 u+20=3665+28991029248*u by unfold source; omega]
  simp only [iter,upY0,upY1,upY2,upY3,upY4,upY5,upY6,upY7,upY8,upY9,upY10,upY11,upY12,upY13,upY14,upY15,upY16,upY17,upY18,upY19,upY20,upY21,upY22,upY23,upY24,upY25,upY26,upY27,upY28,upY29]
def point (a b u : Nat) := 2+2^a*3^b*u
theorem cycle (u : Nat) : iter 2 (2+4*u)=2+3*u := by
  change F (F (2+4*u))=_
  unfold F
  rw [if_pos (by omega : (2+4*u)%2=0)]
  rw [if_neg (by omega : ((2+4*u)/2)%2≠0)]
  omega
theorem cycleOne (C : Nat → Prop) (I : ∀ n,C (F n)↔C n) (u : Nat) :
    C (2+4*u) ↔ C (2+3*u) := by
  have H := iterateC C I 2 (2+4*u)
  rw [cycle] at H
  exact H.symm
theorem cycles (C : Nat → Prop) (I : ∀ n,C (F n)↔C n) (k u : Nat) :
    C (2+4^k*u) ↔ C (2+3^k*u) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
    rw [show 4^k*(4*u)=4*(4^k*u) by ac_rfl]
    have H := cycleOne C I (4^k*u)
    rw [show 3*(4^k*u)=4^k*(3*u) by ac_rfl] at H
    exact H.trans (ih (3*u))
theorem align (C : Nat → Prop) (I : ∀ n,C (F n)↔C n) (a b k u : Nat) :
    C (point (a+2*k) b u) ↔ C (point a (b+k) u) := by
  have H := cycles C I k (2^a*3^b*u)
  unfold point
  rw [Nat.pow_add,Nat.pow_mul,Nat.pow_add]
  change C (2+(2^a*4^k)*3^b*u) ↔ C (2+2^a*(3^b*3^k)*u)
  rw [show (2^a*4^k)*3^b*u=4^k*(2^a*3^b*u) by ac_rfl,
      show 2^a*(3^b*3^k)*u=3^k*(2^a*3^b*u) by ac_rfl]
  exact H
theorem ordered (C : Nat → Prop) (I : ∀ n,C (F n)↔C n) (a b c d u : Nat)
    (H : a+2*b=c+2*d) (P : a≤c) : C (point a b u)↔C (point c d u) := by
  let k := (c-a)/2
  have K : c=a+2*k := by unfold k; omega
  have L : b=d+k := by unfold k; omega
  rw [K,L]
  exact (align C I a d k u).symm
theorem equal (C : Nat → Prop) (I : ∀ n,C (F n)↔C n) (a b c d u : Nat)
    (H : a+2*b=c+2*d) : C (point a b u)↔C (point c d u) := by
  by_cases P : a≤c
  · exact ordered C I a b c d u H P
  · exact (ordered C I c d a b u H.symm (by omega)).symm
#print axioms downX
#print axioms downY
#print axioms upX
#print axioms upY
#print axioms equal
end Positive2Physical
