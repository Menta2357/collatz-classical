import NexoJump65
import K2Hits320
namespace NexoLinks66
open NexoJump65 K2Hits320
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
def check (x : Nat × Nat × Nat × Nat) := ok x.1 x.2.1 x.2.2.1 x.2.2.2
theorem cons (a : Nat × Nat × Nat × Nat) {l : List (Nat × Nat × Nat × Nat)}
  (h : check a = true) (t : l.all check = true) : (a::l).all check = true := by
  simp [List.all_cons,h,t]
theorem book : hits.all check = true := by
  unfold hits
  refine cons (1,8,255,223) hit0 ?_
  refine cons (31,37,230,178) hit1 ?_
  refine cons (39,46,143,114) hit2 ?_
  refine cons (57,64,274,222) hit3 ?_
  refine cons (66,69,148,138) hit4 ?_
  refine cons (79,87,195,139) hit5 ?_
  refine cons (90,92,257,224) hit6 ?_
  refine cons (108,109,11,7) hit7 ?_
  refine cons (112,114,24,0) hit8 ?_
  refine cons (117,119,67,47) hit9 ?_
  refine cons (132,137,152,97) hit10 ?_
  refine cons (152,154,100,84) hit11 ?_
  refine cons (161,163,44,26) hit12 ?_
  refine cons (166,171,228,200) hit13 ?_
  refine cons (182,183,98,86) hit14 ?_
  refine cons (201,205,96,69) hit15 ?_
  refine cons (207,208,20,18) hit16 ?_
  refine cons (241,247,263,225) hit17 ?_
  refine cons (249,250,60,53) hit18 ?_
  refine cons (254,255,8,0) hit19 ?_
  refine cons (266,268,14,0) hit20 ?_
  refine cons (272,281,290,216) hit21 ?_
  refine cons (296,299,50,38) hit22 ?_
  refine cons (308,312,176,153) hit23 ?_
  refine cons (318,322,104,86) hit24 ?_
  refine cons (324,325,10,0) hit25 ?_
  refine cons (336,337,6,0) hit26 ?_
  refine cons (338,344,104,71) hit27 ?_
  refine cons (347,348,110,107) hit28 ?_
  refine cons (365,368,107,83) hit29 ?_
  refine cons (370,379,308,249) hit30 ?_
  refine cons (385,386,303,300) hit31 ?_
  refine cons (388,400,303,231) hit32 ?_
  refine cons (402,404,63,53) hit33 ?_
  refine cons (407,409,306,302) hit34 ?_
  refine cons (420,421,53,51) hit35 ?_
  refine cons (430,439,278,232) hit36 ?_
  refine cons (441,442,109,106) hit37 ?_
  refine cons (447,458,162,89) hit38 ?_
  refine cons (478,480,94,87) hit39 ?_
  refine cons (483,486,67,44) hit40 ?_
  refine cons (488,493,176,146) hit41 ?_
  refine cons (522,523,43,38) hit42 ?_
  refine cons (530,534,101,67) hit43 ?_
  refine cons (556,557,78,60) hit44 ?_
  refine cons (560,567,247,207) hit45 ?_
  refine cons (568,574,279,246) hit46 ?_
  refine cons (593,601,199,162) hit47 ?_
  refine cons (605,619,310,214) hit48 ?_
  refine cons (623,624,55,50) hit49 ?_
  refine cons (628,630,41,28) hit50 ?_
  refine cons (636,637,10,6) hit51 ?_
  refine cons (646,647,45,42) hit52 ?_
  refine cons (655,657,265,247) hit53 ?_
  refine cons (659,661,55,50) hit54 ?_
  refine cons (663,667,110,96) hit55 ?_
  refine cons (680,682,283,274) hit56 ?_
  refine cons (685,693,259,220) hit57 ?_
  refine cons (695,703,277,200) hit58 ?_
  refine cons (705,711,218,185) hit59 ?_
  refine cons (720,734,320,209) hit60 ?_
  refine cons (737,738,6,0) hit61 ?_
  refine cons (741,742,51,49) hit62 ?_
  refine cons (747,755,124,85) hit63 ?_
  refine cons (761,764,57,42) hit64 ?_
  refine cons (773,774,12,10) hit65 ?_
  refine cons (776,777,17,6) hit66 ?_
  refine cons (783,784,28,21) hit67 ?_
  refine cons (789,798,62,19) hit68 ?_
  refine cons (810,811,26,21) hit69 ?_
  rfl
theorem links : Links := by
  intro n m s t h z
  exact jump n m s t (List.all_eq_true.mp book (n,m,s,t) h) z
end NexoLinks66
