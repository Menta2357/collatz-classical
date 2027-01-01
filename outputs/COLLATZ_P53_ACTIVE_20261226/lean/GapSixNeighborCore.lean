import Lean
namespace NexoGapSixNeighbor
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
def F (n : Nat) : Nat := if n % 2 = 0 then n/2 else (3*n+1)/2
def iter : Nat → Nat → Nat | 0,n => n | k+1,n => iter k (F n)
def C (n : Nat) : Prop := ∃ k, iter k n = 1
def X (j : Nat) := 3*j+2
def Y (j : Nat) := 27*j+20
def P (j : Nat) := C (X j) → C (Y j)
theorem shift1 (n : Nat) : C (F n) ↔ C n := by
  constructor
  · rintro ⟨k,h⟩; exact ⟨k+1,h⟩
  · rintro ⟨k,h⟩
    cases k with
    | zero => change n=1 at h; subst n; exact ⟨1,by decide +kernel⟩
    | succ k => exact ⟨k,h⟩
theorem shift (k n : Nat) : C (iter k n) ↔ C n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact (ih (F n)).trans (shift1 n)
theorem meet {a b k l : Nat} (h : iter k a = iter l b) : C a → C b := by
  intro ha
  have ha' := (shift k a).mpr ha
  rw [h] at ha'
  exact (shift l b).mp ha'


def DP (t : Nat) := (1695560 + 38263752*t)
def J (t : Nat) := (4335737869 + 97844723712*t)
def K (t : Nat) := (45163935 + 1019215872*t)
theorem left_0 (t : Nat) : F (81386876 + 1836660096*t) = (40693438 + 918330048*t) := by
  unfold F
  rw [if_pos (by omega : (81386876 + 1836660096*t) % 2 = 0)]
  omega
theorem left_1 (t : Nat) : F (40693438 + 918330048*t) = (20346719 + 459165024*t) := by
  unfold F
  rw [if_pos (by omega : (40693438 + 918330048*t) % 2 = 0)]
  omega
theorem left_2 (t : Nat) : F (20346719 + 459165024*t) = (30520079 + 688747536*t) := by
  unfold F
  rw [if_neg (by omega : (20346719 + 459165024*t) % 2 ≠ 0)]
  omega
theorem left (t : Nat) : iter 3 (48*DP t+2-6) = (30520079 + 688747536*t) := by
  have h : (48*DP t+2-6) = (81386876 + 1836660096*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
  rw [h]
  rw [iter,left_0 t]
  rw [iter,left_1 t]
  rw [iter,left_2 t]
  rfl
theorem right_0 (t : Nat) : F (81386882 + 1836660096*t) = (40693441 + 918330048*t) := by
  unfold F
  rw [if_pos (by omega : (81386882 + 1836660096*t) % 2 = 0)]
  omega
theorem right_1 (t : Nat) : F (40693441 + 918330048*t) = (61040162 + 1377495072*t) := by
  unfold F
  rw [if_neg (by omega : (40693441 + 918330048*t) % 2 ≠ 0)]
  omega
theorem right_2 (t : Nat) : F (61040162 + 1377495072*t) = (30520081 + 688747536*t) := by
  unfold F
  rw [if_pos (by omega : (61040162 + 1377495072*t) % 2 = 0)]
  omega
theorem right (t : Nat) : iter 3 (48*DP t+2) = (30520081 + 688747536*t) := by
  have h : (48*DP t+2) = (81386882 + 1836660096*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
  rw [h]
  rw [iter,right_0 t]
  rw [iter,right_1 t]
  rw [iter,right_2 t]
  rfl
theorem pa_0 (t : Nat) : F (30520079 + 688747536*t) = (45780119 + 1033121304*t) := by
  unfold F
  rw [if_neg (by omega : (30520079 + 688747536*t) % 2 ≠ 0)]
  omega
theorem pa_1 (t : Nat) : F (45780119 + 1033121304*t) = (68670179 + 1549681956*t) := by
  unfold F
  rw [if_neg (by omega : (45780119 + 1033121304*t) % 2 ≠ 0)]
  omega
theorem pa_2 (t : Nat) : F (68670179 + 1549681956*t) = (103005269 + 2324522934*t) := by
  unfold F
  rw [if_neg (by omega : (68670179 + 1549681956*t) % 2 ≠ 0)]
  omega
theorem pa_3 (t : Nat) : F (103005269 + 2324522934*t) = (154507904 + 3486784401*t) := by
  unfold F
  rw [if_neg (by omega : (103005269 + 2324522934*t) % 2 ≠ 0)]
  omega
theorem pa (t : Nat) : iter 4 (18*DP t-1) = (154507904 + 3486784401*t) := by
  have h : (18*DP t-1) = (30520079 + 688747536*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
  rw [h]
  rw [iter,pa_0 t]
  rw [iter,pa_1 t]
  rw [iter,pa_2 t]
  rw [iter,pa_3 t]
  rfl
theorem pjx_0 (t : Nat) : F (13007213609 + 293534171136*t) = (19510820414 + 440301256704*t) := by
  unfold F
  rw [if_neg (by omega : (13007213609 + 293534171136*t) % 2 ≠ 0)]
  omega
theorem pjx_1 (t : Nat) : F (19510820414 + 440301256704*t) = (9755410207 + 220150628352*t) := by
  unfold F
  rw [if_pos (by omega : (19510820414 + 440301256704*t) % 2 = 0)]
  omega
theorem pjx_2 (t : Nat) : F (9755410207 + 220150628352*t) = (14633115311 + 330225942528*t) := by
  unfold F
  rw [if_neg (by omega : (9755410207 + 220150628352*t) % 2 ≠ 0)]
  omega
theorem pjx_3 (t : Nat) : F (14633115311 + 330225942528*t) = (21949672967 + 495338913792*t) := by
  unfold F
  rw [if_neg (by omega : (14633115311 + 330225942528*t) % 2 ≠ 0)]
  omega
theorem pjx_4 (t : Nat) : F (21949672967 + 495338913792*t) = (32924509451 + 743008370688*t) := by
  unfold F
  rw [if_neg (by omega : (21949672967 + 495338913792*t) % 2 ≠ 0)]
  omega
theorem pjx_5 (t : Nat) : F (32924509451 + 743008370688*t) = (49386764177 + 1114512556032*t) := by
  unfold F
  rw [if_neg (by omega : (32924509451 + 743008370688*t) % 2 ≠ 0)]
  omega
theorem pjx_6 (t : Nat) : F (49386764177 + 1114512556032*t) = (74080146266 + 1671768834048*t) := by
  unfold F
  rw [if_neg (by omega : (49386764177 + 1114512556032*t) % 2 ≠ 0)]
  omega
theorem pjx_7 (t : Nat) : F (74080146266 + 1671768834048*t) = (37040073133 + 835884417024*t) := by
  unfold F
  rw [if_pos (by omega : (74080146266 + 1671768834048*t) % 2 = 0)]
  omega
theorem pjx_8 (t : Nat) : F (37040073133 + 835884417024*t) = (55560109700 + 1253826625536*t) := by
  unfold F
  rw [if_neg (by omega : (37040073133 + 835884417024*t) % 2 ≠ 0)]
  omega
theorem pjx_9 (t : Nat) : F (55560109700 + 1253826625536*t) = (27780054850 + 626913312768*t) := by
  unfold F
  rw [if_pos (by omega : (55560109700 + 1253826625536*t) % 2 = 0)]
  omega
theorem pjx_10 (t : Nat) : F (27780054850 + 626913312768*t) = (13890027425 + 313456656384*t) := by
  unfold F
  rw [if_pos (by omega : (27780054850 + 626913312768*t) % 2 = 0)]
  omega
theorem pjx_11 (t : Nat) : F (13890027425 + 313456656384*t) = (20835041138 + 470184984576*t) := by
  unfold F
  rw [if_neg (by omega : (13890027425 + 313456656384*t) % 2 ≠ 0)]
  omega
theorem pjx_12 (t : Nat) : F (20835041138 + 470184984576*t) = (10417520569 + 235092492288*t) := by
  unfold F
  rw [if_pos (by omega : (20835041138 + 470184984576*t) % 2 = 0)]
  omega
theorem pjx_13 (t : Nat) : F (10417520569 + 235092492288*t) = (15626280854 + 352638738432*t) := by
  unfold F
  rw [if_neg (by omega : (10417520569 + 235092492288*t) % 2 ≠ 0)]
  omega
theorem pjx_14 (t : Nat) : F (15626280854 + 352638738432*t) = (7813140427 + 176319369216*t) := by
  unfold F
  rw [if_pos (by omega : (15626280854 + 352638738432*t) % 2 = 0)]
  omega
theorem pjx_15 (t : Nat) : F (7813140427 + 176319369216*t) = (11719710641 + 264479053824*t) := by
  unfold F
  rw [if_neg (by omega : (7813140427 + 176319369216*t) % 2 ≠ 0)]
  omega
theorem pjx_16 (t : Nat) : F (11719710641 + 264479053824*t) = (17579565962 + 396718580736*t) := by
  unfold F
  rw [if_neg (by omega : (11719710641 + 264479053824*t) % 2 ≠ 0)]
  omega
theorem pjx_17 (t : Nat) : F (17579565962 + 396718580736*t) = (8789782981 + 198359290368*t) := by
  unfold F
  rw [if_pos (by omega : (17579565962 + 396718580736*t) % 2 = 0)]
  omega
theorem pjx_18 (t : Nat) : F (8789782981 + 198359290368*t) = (13184674472 + 297538935552*t) := by
  unfold F
  rw [if_neg (by omega : (8789782981 + 198359290368*t) % 2 ≠ 0)]
  omega
theorem pjx_19 (t : Nat) : F (13184674472 + 297538935552*t) = (6592337236 + 148769467776*t) := by
  unfold F
  rw [if_pos (by omega : (13184674472 + 297538935552*t) % 2 = 0)]
  omega
theorem pjx_20 (t : Nat) : F (6592337236 + 148769467776*t) = (3296168618 + 74384733888*t) := by
  unfold F
  rw [if_pos (by omega : (6592337236 + 148769467776*t) % 2 = 0)]
  omega
theorem pjx_21 (t : Nat) : F (3296168618 + 74384733888*t) = (1648084309 + 37192366944*t) := by
  unfold F
  rw [if_pos (by omega : (3296168618 + 74384733888*t) % 2 = 0)]
  omega
theorem pjx_22 (t : Nat) : F (1648084309 + 37192366944*t) = (2472126464 + 55788550416*t) := by
  unfold F
  rw [if_neg (by omega : (1648084309 + 37192366944*t) % 2 ≠ 0)]
  omega
theorem pjx_23 (t : Nat) : F (2472126464 + 55788550416*t) = (1236063232 + 27894275208*t) := by
  unfold F
  rw [if_pos (by omega : (2472126464 + 55788550416*t) % 2 = 0)]
  omega
theorem pjx_24 (t : Nat) : F (1236063232 + 27894275208*t) = (618031616 + 13947137604*t) := by
  unfold F
  rw [if_pos (by omega : (1236063232 + 27894275208*t) % 2 = 0)]
  omega
theorem pjx_25 (t : Nat) : F (618031616 + 13947137604*t) = (309015808 + 6973568802*t) := by
  unfold F
  rw [if_pos (by omega : (618031616 + 13947137604*t) % 2 = 0)]
  omega
theorem pjx_26 (t : Nat) : F (309015808 + 6973568802*t) = (154507904 + 3486784401*t) := by
  unfold F
  rw [if_pos (by omega : (309015808 + 6973568802*t) % 2 = 0)]
  omega
theorem pjx (t : Nat) : iter 27 (X (J t)) = (154507904 + 3486784401*t) := by
  have h : (X (J t)) = (13007213609 + 293534171136*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
  rw [h]
  rw [iter,pjx_0 t]
  rw [iter,pjx_1 t]
  rw [iter,pjx_2 t]
  rw [iter,pjx_3 t]
  rw [iter,pjx_4 t]
  rw [iter,pjx_5 t]
  rw [iter,pjx_6 t]
  rw [iter,pjx_7 t]
  rw [iter,pjx_8 t]
  rw [iter,pjx_9 t]
  rw [iter,pjx_10 t]
  rw [iter,pjx_11 t]
  rw [iter,pjx_12 t]
  rw [iter,pjx_13 t]
  rw [iter,pjx_14 t]
  rw [iter,pjx_15 t]
  rw [iter,pjx_16 t]
  rw [iter,pjx_17 t]
  rw [iter,pjx_18 t]
  rw [iter,pjx_19 t]
  rw [iter,pjx_20 t]
  rw [iter,pjx_21 t]
  rw [iter,pjx_22 t]
  rw [iter,pjx_23 t]
  rw [iter,pjx_24 t]
  rw [iter,pjx_25 t]
  rw [iter,pjx_26 t]
  rfl
theorem pjy_0 (t : Nat) : F (117064922483 + 2641807540224*t) = (175597383725 + 3962711310336*t) := by
  unfold F
  rw [if_neg (by omega : (117064922483 + 2641807540224*t) % 2 ≠ 0)]
  omega
theorem pjy_1 (t : Nat) : F (175597383725 + 3962711310336*t) = (263396075588 + 5944066965504*t) := by
  unfold F
  rw [if_neg (by omega : (175597383725 + 3962711310336*t) % 2 ≠ 0)]
  omega
theorem pjy_2 (t : Nat) : F (263396075588 + 5944066965504*t) = (131698037794 + 2972033482752*t) := by
  unfold F
  rw [if_pos (by omega : (263396075588 + 5944066965504*t) % 2 = 0)]
  omega
theorem pjy_3 (t : Nat) : F (131698037794 + 2972033482752*t) = (65849018897 + 1486016741376*t) := by
  unfold F
  rw [if_pos (by omega : (131698037794 + 2972033482752*t) % 2 = 0)]
  omega
theorem pjy_4 (t : Nat) : F (65849018897 + 1486016741376*t) = (98773528346 + 2229025112064*t) := by
  unfold F
  rw [if_neg (by omega : (65849018897 + 1486016741376*t) % 2 ≠ 0)]
  omega
theorem pjy_5 (t : Nat) : F (98773528346 + 2229025112064*t) = (49386764173 + 1114512556032*t) := by
  unfold F
  rw [if_pos (by omega : (98773528346 + 2229025112064*t) % 2 = 0)]
  omega
theorem pjy_6 (t : Nat) : F (49386764173 + 1114512556032*t) = (74080146260 + 1671768834048*t) := by
  unfold F
  rw [if_neg (by omega : (49386764173 + 1114512556032*t) % 2 ≠ 0)]
  omega
theorem pjy_7 (t : Nat) : F (74080146260 + 1671768834048*t) = (37040073130 + 835884417024*t) := by
  unfold F
  rw [if_pos (by omega : (74080146260 + 1671768834048*t) % 2 = 0)]
  omega
theorem pjy_8 (t : Nat) : F (37040073130 + 835884417024*t) = (18520036565 + 417942208512*t) := by
  unfold F
  rw [if_pos (by omega : (37040073130 + 835884417024*t) % 2 = 0)]
  omega
theorem pjy_9 (t : Nat) : F (18520036565 + 417942208512*t) = (27780054848 + 626913312768*t) := by
  unfold F
  rw [if_neg (by omega : (18520036565 + 417942208512*t) % 2 ≠ 0)]
  omega
theorem pjy_10 (t : Nat) : F (27780054848 + 626913312768*t) = (13890027424 + 313456656384*t) := by
  unfold F
  rw [if_pos (by omega : (27780054848 + 626913312768*t) % 2 = 0)]
  omega
theorem pjy_11 (t : Nat) : F (13890027424 + 313456656384*t) = (6945013712 + 156728328192*t) := by
  unfold F
  rw [if_pos (by omega : (13890027424 + 313456656384*t) % 2 = 0)]
  omega
theorem pjy_12 (t : Nat) : F (6945013712 + 156728328192*t) = (3472506856 + 78364164096*t) := by
  unfold F
  rw [if_pos (by omega : (6945013712 + 156728328192*t) % 2 = 0)]
  omega
theorem pjy_13 (t : Nat) : F (3472506856 + 78364164096*t) = (1736253428 + 39182082048*t) := by
  unfold F
  rw [if_pos (by omega : (3472506856 + 78364164096*t) % 2 = 0)]
  omega
theorem pjy_14 (t : Nat) : F (1736253428 + 39182082048*t) = (868126714 + 19591041024*t) := by
  unfold F
  rw [if_pos (by omega : (1736253428 + 39182082048*t) % 2 = 0)]
  omega
theorem pjy_15 (t : Nat) : F (868126714 + 19591041024*t) = (434063357 + 9795520512*t) := by
  unfold F
  rw [if_pos (by omega : (868126714 + 19591041024*t) % 2 = 0)]
  omega
theorem pjy_16 (t : Nat) : F (434063357 + 9795520512*t) = (651095036 + 14693280768*t) := by
  unfold F
  rw [if_neg (by omega : (434063357 + 9795520512*t) % 2 ≠ 0)]
  omega
theorem pjy_17 (t : Nat) : F (651095036 + 14693280768*t) = (325547518 + 7346640384*t) := by
  unfold F
  rw [if_pos (by omega : (651095036 + 14693280768*t) % 2 = 0)]
  omega
theorem pjy_18 (t : Nat) : F (325547518 + 7346640384*t) = (162773759 + 3673320192*t) := by
  unfold F
  rw [if_pos (by omega : (325547518 + 7346640384*t) % 2 = 0)]
  omega
theorem pjy (t : Nat) : iter 19 (Y (J t)) = (162773759 + 3673320192*t) := by
  have h : (Y (J t)) = (117064922483 + 2641807540224*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
  rw [h]
  rw [iter,pjy_0 t]
  rw [iter,pjy_1 t]
  rw [iter,pjy_2 t]
  rw [iter,pjy_3 t]
  rw [iter,pjy_4 t]
  rw [iter,pjy_5 t]
  rw [iter,pjy_6 t]
  rw [iter,pjy_7 t]
  rw [iter,pjy_8 t]
  rw [iter,pjy_9 t]
  rw [iter,pjy_10 t]
  rw [iter,pjy_11 t]
  rw [iter,pjy_12 t]
  rw [iter,pjy_13 t]
  rw [iter,pjy_14 t]
  rw [iter,pjy_15 t]
  rw [iter,pjy_16 t]
  rw [iter,pjy_17 t]
  rw [iter,pjy_18 t]
  rfl
theorem pkx_0 (t : Nat) : F (135491807 + 3057647616*t) = (203237711 + 4586471424*t) := by
  unfold F
  rw [if_neg (by omega : (135491807 + 3057647616*t) % 2 ≠ 0)]
  omega
theorem pkx_1 (t : Nat) : F (203237711 + 4586471424*t) = (304856567 + 6879707136*t) := by
  unfold F
  rw [if_neg (by omega : (203237711 + 4586471424*t) % 2 ≠ 0)]
  omega
theorem pkx_2 (t : Nat) : F (304856567 + 6879707136*t) = (457284851 + 10319560704*t) := by
  unfold F
  rw [if_neg (by omega : (304856567 + 6879707136*t) % 2 ≠ 0)]
  omega
theorem pkx_3 (t : Nat) : F (457284851 + 10319560704*t) = (685927277 + 15479341056*t) := by
  unfold F
  rw [if_neg (by omega : (457284851 + 10319560704*t) % 2 ≠ 0)]
  omega
theorem pkx_4 (t : Nat) : F (685927277 + 15479341056*t) = (1028890916 + 23219011584*t) := by
  unfold F
  rw [if_neg (by omega : (685927277 + 15479341056*t) % 2 ≠ 0)]
  omega
theorem pkx_5 (t : Nat) : F (1028890916 + 23219011584*t) = (514445458 + 11609505792*t) := by
  unfold F
  rw [if_pos (by omega : (1028890916 + 23219011584*t) % 2 = 0)]
  omega
theorem pkx_6 (t : Nat) : F (514445458 + 11609505792*t) = (257222729 + 5804752896*t) := by
  unfold F
  rw [if_pos (by omega : (514445458 + 11609505792*t) % 2 = 0)]
  omega
theorem pkx_7 (t : Nat) : F (257222729 + 5804752896*t) = (385834094 + 8707129344*t) := by
  unfold F
  rw [if_neg (by omega : (257222729 + 5804752896*t) % 2 ≠ 0)]
  omega
theorem pkx_8 (t : Nat) : F (385834094 + 8707129344*t) = (192917047 + 4353564672*t) := by
  unfold F
  rw [if_pos (by omega : (385834094 + 8707129344*t) % 2 = 0)]
  omega
theorem pkx_9 (t : Nat) : F (192917047 + 4353564672*t) = (289375571 + 6530347008*t) := by
  unfold F
  rw [if_neg (by omega : (192917047 + 4353564672*t) % 2 ≠ 0)]
  omega
theorem pkx_10 (t : Nat) : F (289375571 + 6530347008*t) = (434063357 + 9795520512*t) := by
  unfold F
  rw [if_neg (by omega : (289375571 + 6530347008*t) % 2 ≠ 0)]
  omega
theorem pkx_11 (t : Nat) : F (434063357 + 9795520512*t) = (651095036 + 14693280768*t) := by
  unfold F
  rw [if_neg (by omega : (434063357 + 9795520512*t) % 2 ≠ 0)]
  omega
theorem pkx_12 (t : Nat) : F (651095036 + 14693280768*t) = (325547518 + 7346640384*t) := by
  unfold F
  rw [if_pos (by omega : (651095036 + 14693280768*t) % 2 = 0)]
  omega
theorem pkx_13 (t : Nat) : F (325547518 + 7346640384*t) = (162773759 + 3673320192*t) := by
  unfold F
  rw [if_pos (by omega : (325547518 + 7346640384*t) % 2 = 0)]
  omega
theorem pkx (t : Nat) : iter 14 (X (K t)) = (162773759 + 3673320192*t) := by
  have h : (X (K t)) = (135491807 + 3057647616*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
  rw [h]
  rw [iter,pkx_0 t]
  rw [iter,pkx_1 t]
  rw [iter,pkx_2 t]
  rw [iter,pkx_3 t]
  rw [iter,pkx_4 t]
  rw [iter,pkx_5 t]
  rw [iter,pkx_6 t]
  rw [iter,pkx_7 t]
  rw [iter,pkx_8 t]
  rw [iter,pkx_9 t]
  rw [iter,pkx_10 t]
  rw [iter,pkx_11 t]
  rw [iter,pkx_12 t]
  rw [iter,pkx_13 t]
  rfl
theorem pky_0 (t : Nat) : F (1219426265 + 27518828544*t) = (1829139398 + 41278242816*t) := by
  unfold F
  rw [if_neg (by omega : (1219426265 + 27518828544*t) % 2 ≠ 0)]
  omega
theorem pky_1 (t : Nat) : F (1829139398 + 41278242816*t) = (914569699 + 20639121408*t) := by
  unfold F
  rw [if_pos (by omega : (1829139398 + 41278242816*t) % 2 = 0)]
  omega
theorem pky_2 (t : Nat) : F (914569699 + 20639121408*t) = (1371854549 + 30958682112*t) := by
  unfold F
  rw [if_neg (by omega : (914569699 + 20639121408*t) % 2 ≠ 0)]
  omega
theorem pky_3 (t : Nat) : F (1371854549 + 30958682112*t) = (2057781824 + 46438023168*t) := by
  unfold F
  rw [if_neg (by omega : (1371854549 + 30958682112*t) % 2 ≠ 0)]
  omega
theorem pky_4 (t : Nat) : F (2057781824 + 46438023168*t) = (1028890912 + 23219011584*t) := by
  unfold F
  rw [if_pos (by omega : (2057781824 + 46438023168*t) % 2 = 0)]
  omega
theorem pky_5 (t : Nat) : F (1028890912 + 23219011584*t) = (514445456 + 11609505792*t) := by
  unfold F
  rw [if_pos (by omega : (1028890912 + 23219011584*t) % 2 = 0)]
  omega
theorem pky_6 (t : Nat) : F (514445456 + 11609505792*t) = (257222728 + 5804752896*t) := by
  unfold F
  rw [if_pos (by omega : (514445456 + 11609505792*t) % 2 = 0)]
  omega
theorem pky_7 (t : Nat) : F (257222728 + 5804752896*t) = (128611364 + 2902376448*t) := by
  unfold F
  rw [if_pos (by omega : (257222728 + 5804752896*t) % 2 = 0)]
  omega
theorem pky_8 (t : Nat) : F (128611364 + 2902376448*t) = (64305682 + 1451188224*t) := by
  unfold F
  rw [if_pos (by omega : (128611364 + 2902376448*t) % 2 = 0)]
  omega
theorem pky_9 (t : Nat) : F (64305682 + 1451188224*t) = (32152841 + 725594112*t) := by
  unfold F
  rw [if_pos (by omega : (64305682 + 1451188224*t) % 2 = 0)]
  omega
theorem pky_10 (t : Nat) : F (32152841 + 725594112*t) = (48229262 + 1088391168*t) := by
  unfold F
  rw [if_neg (by omega : (32152841 + 725594112*t) % 2 ≠ 0)]
  omega
theorem pky_11 (t : Nat) : F (48229262 + 1088391168*t) = (24114631 + 544195584*t) := by
  unfold F
  rw [if_pos (by omega : (48229262 + 1088391168*t) % 2 = 0)]
  omega
theorem pky_12 (t : Nat) : F (24114631 + 544195584*t) = (36171947 + 816293376*t) := by
  unfold F
  rw [if_neg (by omega : (24114631 + 544195584*t) % 2 ≠ 0)]
  omega
theorem pky_13 (t : Nat) : F (36171947 + 816293376*t) = (54257921 + 1224440064*t) := by
  unfold F
  rw [if_neg (by omega : (36171947 + 816293376*t) % 2 ≠ 0)]
  omega
theorem pky_14 (t : Nat) : F (54257921 + 1224440064*t) = (81386882 + 1836660096*t) := by
  unfold F
  rw [if_neg (by omega : (54257921 + 1224440064*t) % 2 ≠ 0)]
  omega
theorem pky_15 (t : Nat) : F (81386882 + 1836660096*t) = (40693441 + 918330048*t) := by
  unfold F
  rw [if_pos (by omega : (81386882 + 1836660096*t) % 2 = 0)]
  omega
theorem pky_16 (t : Nat) : F (40693441 + 918330048*t) = (61040162 + 1377495072*t) := by
  unfold F
  rw [if_neg (by omega : (40693441 + 918330048*t) % 2 ≠ 0)]
  omega
theorem pky_17 (t : Nat) : F (61040162 + 1377495072*t) = (30520081 + 688747536*t) := by
  unfold F
  rw [if_pos (by omega : (61040162 + 1377495072*t) % 2 = 0)]
  omega
theorem pky (t : Nat) : iter 18 (Y (K t)) = (30520081 + 688747536*t) := by
  have h : (Y (K t)) = (1219426265 + 27518828544*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
  rw [h]
  rw [iter,pky_0 t]
  rw [iter,pky_1 t]
  rw [iter,pky_2 t]
  rw [iter,pky_3 t]
  rw [iter,pky_4 t]
  rw [iter,pky_5 t]
  rw [iter,pky_6 t]
  rw [iter,pky_7 t]
  rw [iter,pky_8 t]
  rw [iter,pky_9 t]
  rw [iter,pky_10 t]
  rw [iter,pky_11 t]
  rw [iter,pky_12 t]
  rw [iter,pky_13 t]
  rw [iter,pky_14 t]
  rw [iter,pky_15 t]
  rw [iter,pky_16 t]
  rw [iter,pky_17 t]
  rfl
theorem block28L_0 (t : Nat) : F (22 + 32*t) = (11 + 16*t) := by
  unfold F
  rw [if_pos (by omega : (22 + 32*t) % 2 = 0)]
  omega
theorem block28L_1 (t : Nat) : F (11 + 16*t) = (17 + 24*t) := by
  unfold F
  rw [if_neg (by omega : (11 + 16*t) % 2 ≠ 0)]
  omega
theorem block28L_2 (t : Nat) : F (17 + 24*t) = (26 + 36*t) := by
  unfold F
  rw [if_neg (by omega : (17 + 24*t) % 2 ≠ 0)]
  omega
theorem block28L_3 (t : Nat) : F (26 + 36*t) = (13 + 18*t) := by
  unfold F
  rw [if_pos (by omega : (26 + 36*t) % 2 = 0)]
  omega
theorem block28L_4 (t : Nat) : F (13 + 18*t) = (20 + 27*t) := by
  unfold F
  rw [if_neg (by omega : (13 + 18*t) % 2 ≠ 0)]
  omega
theorem block28L (t : Nat) : iter 5 (28+32*t-6) = (20 + 27*t) := by
  have h : (28+32*t-6) = (22 + 32*t) := by omega
  rw [h]
  rw [iter,block28L_0 t]
  rw [iter,block28L_1 t]
  rw [iter,block28L_2 t]
  rw [iter,block28L_3 t]
  rw [iter,block28L_4 t]
  rfl
theorem block28R_0 (t : Nat) : F (28 + 32*t) = (14 + 16*t) := by
  unfold F
  rw [if_pos (by omega : (28 + 32*t) % 2 = 0)]
  omega
theorem block28R_1 (t : Nat) : F (14 + 16*t) = (7 + 8*t) := by
  unfold F
  rw [if_pos (by omega : (14 + 16*t) % 2 = 0)]
  omega
theorem block28R_2 (t : Nat) : F (7 + 8*t) = (11 + 12*t) := by
  unfold F
  rw [if_neg (by omega : (7 + 8*t) % 2 ≠ 0)]
  omega
theorem block28R_3 (t : Nat) : F (11 + 12*t) = (17 + 18*t) := by
  unfold F
  rw [if_neg (by omega : (11 + 12*t) % 2 ≠ 0)]
  omega
theorem block28R_4 (t : Nat) : F (17 + 18*t) = (26 + 27*t) := by
  unfold F
  rw [if_neg (by omega : (17 + 18*t) % 2 ≠ 0)]
  omega
theorem block28R (t : Nat) : iter 5 (28+32*t) = (26 + 27*t) := by
  have h : (28+32*t) = (28 + 32*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
  rw [h]
  rw [iter,block28R_0 t]
  rw [iter,block28R_1 t]
  rw [iter,block28R_2 t]
  rw [iter,block28R_3 t]
  rw [iter,block28R_4 t]
  rfl
theorem block29L_0 (t : Nat) : F (23 + 32*t) = (35 + 48*t) := by
  unfold F
  rw [if_neg (by omega : (23 + 32*t) % 2 ≠ 0)]
  omega
theorem block29L_1 (t : Nat) : F (35 + 48*t) = (53 + 72*t) := by
  unfold F
  rw [if_neg (by omega : (35 + 48*t) % 2 ≠ 0)]
  omega
theorem block29L_2 (t : Nat) : F (53 + 72*t) = (80 + 108*t) := by
  unfold F
  rw [if_neg (by omega : (53 + 72*t) % 2 ≠ 0)]
  omega
theorem block29L_3 (t : Nat) : F (80 + 108*t) = (40 + 54*t) := by
  unfold F
  rw [if_pos (by omega : (80 + 108*t) % 2 = 0)]
  omega
theorem block29L_4 (t : Nat) : F (40 + 54*t) = (20 + 27*t) := by
  unfold F
  rw [if_pos (by omega : (40 + 54*t) % 2 = 0)]
  omega
theorem block29L (t : Nat) : iter 5 (29+32*t-6) = (20 + 27*t) := by
  have h : (29+32*t-6) = (23 + 32*t) := by omega
  rw [h]
  rw [iter,block29L_0 t]
  rw [iter,block29L_1 t]
  rw [iter,block29L_2 t]
  rw [iter,block29L_3 t]
  rw [iter,block29L_4 t]
  rfl
theorem block29R_0 (t : Nat) : F (29 + 32*t) = (44 + 48*t) := by
  unfold F
  rw [if_neg (by omega : (29 + 32*t) % 2 ≠ 0)]
  omega
theorem block29R_1 (t : Nat) : F (44 + 48*t) = (22 + 24*t) := by
  unfold F
  rw [if_pos (by omega : (44 + 48*t) % 2 = 0)]
  omega
theorem block29R_2 (t : Nat) : F (22 + 24*t) = (11 + 12*t) := by
  unfold F
  rw [if_pos (by omega : (22 + 24*t) % 2 = 0)]
  omega
theorem block29R_3 (t : Nat) : F (11 + 12*t) = (17 + 18*t) := by
  unfold F
  rw [if_neg (by omega : (11 + 12*t) % 2 ≠ 0)]
  omega
theorem block29R_4 (t : Nat) : F (17 + 18*t) = (26 + 27*t) := by
  unfold F
  rw [if_neg (by omega : (17 + 18*t) % 2 ≠ 0)]
  omega
theorem block29R (t : Nat) : iter 5 (29+32*t) = (26 + 27*t) := by
  have h : (29+32*t) = (29 + 32*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
  rw [h]
  rw [iter,block29R_0 t]
  rw [iter,block29R_1 t]
  rw [iter,block29R_2 t]
  rw [iter,block29R_3 t]
  rw [iter,block29R_4 t]
  rfl
def U (t : Nat) := (1284663061 + 28991029248*t)

theorem repairKX_0 (t : Nat) : F (135491807 + 3057647616*t) = (203237711 + 4586471424*t) := by
  unfold F
  rw [if_neg (by omega : (135491807 + 3057647616*t) % 2 ≠ 0)]
  omega
theorem repairKX (t : Nat) : iter 1 (X (K t)) = (203237711 + 4586471424*t) := by
  have h : (X (K t)) = (135491807 + 3057647616*t) := by simp only [U,K,X,Y] <;> omega
  rw [h]
  rw [iter,repairKX_0 t]
  rfl
theorem repairUX_0 (t : Nat) : F (3853989185 + 86973087744*t) = (5780983778 + 130459631616*t) := by
  unfold F
  rw [if_neg (by omega : (3853989185 + 86973087744*t) % 2 ≠ 0)]
  omega
theorem repairUX_1 (t : Nat) : F (5780983778 + 130459631616*t) = (2890491889 + 65229815808*t) := by
  unfold F
  rw [if_pos (by omega : (5780983778 + 130459631616*t) % 2 = 0)]
  omega
theorem repairUX_2 (t : Nat) : F (2890491889 + 65229815808*t) = (4335737834 + 97844723712*t) := by
  unfold F
  rw [if_neg (by omega : (2890491889 + 65229815808*t) % 2 ≠ 0)]
  omega
theorem repairUX_3 (t : Nat) : F (4335737834 + 97844723712*t) = (2167868917 + 48922361856*t) := by
  unfold F
  rw [if_pos (by omega : (4335737834 + 97844723712*t) % 2 = 0)]
  omega
theorem repairUX_4 (t : Nat) : F (2167868917 + 48922361856*t) = (3251803376 + 73383542784*t) := by
  unfold F
  rw [if_neg (by omega : (2167868917 + 48922361856*t) % 2 ≠ 0)]
  omega
theorem repairUX_5 (t : Nat) : F (3251803376 + 73383542784*t) = (1625901688 + 36691771392*t) := by
  unfold F
  rw [if_pos (by omega : (3251803376 + 73383542784*t) % 2 = 0)]
  omega
theorem repairUX_6 (t : Nat) : F (1625901688 + 36691771392*t) = (812950844 + 18345885696*t) := by
  unfold F
  rw [if_pos (by omega : (1625901688 + 36691771392*t) % 2 = 0)]
  omega
theorem repairUX_7 (t : Nat) : F (812950844 + 18345885696*t) = (406475422 + 9172942848*t) := by
  unfold F
  rw [if_pos (by omega : (812950844 + 18345885696*t) % 2 = 0)]
  omega
theorem repairUX_8 (t : Nat) : F (406475422 + 9172942848*t) = (203237711 + 4586471424*t) := by
  unfold F
  rw [if_pos (by omega : (406475422 + 9172942848*t) % 2 = 0)]
  omega
theorem repairUX (t : Nat) : iter 9 (X (U t)) = (203237711 + 4586471424*t) := by
  have h : (X (U t)) = (3853989185 + 86973087744*t) := by simp only [U,K,X,Y] <;> omega
  rw [h]
  rw [iter,repairUX_0 t]
  rw [iter,repairUX_1 t]
  rw [iter,repairUX_2 t]
  rw [iter,repairUX_3 t]
  rw [iter,repairUX_4 t]
  rw [iter,repairUX_5 t]
  rw [iter,repairUX_6 t]
  rw [iter,repairUX_7 t]
  rw [iter,repairUX_8 t]
  rfl
theorem repairUY_0 (t : Nat) : F (34685902667 + 782757789696*t) = (52028854001 + 1174136684544*t) := by
  unfold F
  rw [if_neg (by omega : (34685902667 + 782757789696*t) % 2 ≠ 0)]
  omega
theorem repairUY_1 (t : Nat) : F (52028854001 + 1174136684544*t) = (78043281002 + 1761205026816*t) := by
  unfold F
  rw [if_neg (by omega : (52028854001 + 1174136684544*t) % 2 ≠ 0)]
  omega
theorem repairUY_2 (t : Nat) : F (78043281002 + 1761205026816*t) = (39021640501 + 880602513408*t) := by
  unfold F
  rw [if_pos (by omega : (78043281002 + 1761205026816*t) % 2 = 0)]
  omega
theorem repairUY_3 (t : Nat) : F (39021640501 + 880602513408*t) = (58532460752 + 1320903770112*t) := by
  unfold F
  rw [if_neg (by omega : (39021640501 + 880602513408*t) % 2 ≠ 0)]
  omega
theorem repairUY_4 (t : Nat) : F (58532460752 + 1320903770112*t) = (29266230376 + 660451885056*t) := by
  unfold F
  rw [if_pos (by omega : (58532460752 + 1320903770112*t) % 2 = 0)]
  omega
theorem repairUY_5 (t : Nat) : F (29266230376 + 660451885056*t) = (14633115188 + 330225942528*t) := by
  unfold F
  rw [if_pos (by omega : (29266230376 + 660451885056*t) % 2 = 0)]
  omega
theorem repairUY_6 (t : Nat) : F (14633115188 + 330225942528*t) = (7316557594 + 165112971264*t) := by
  unfold F
  rw [if_pos (by omega : (14633115188 + 330225942528*t) % 2 = 0)]
  omega
theorem repairUY_7 (t : Nat) : F (7316557594 + 165112971264*t) = (3658278797 + 82556485632*t) := by
  unfold F
  rw [if_pos (by omega : (7316557594 + 165112971264*t) % 2 = 0)]
  omega
theorem repairUY_8 (t : Nat) : F (3658278797 + 82556485632*t) = (5487418196 + 123834728448*t) := by
  unfold F
  rw [if_neg (by omega : (3658278797 + 82556485632*t) % 2 ≠ 0)]
  omega
theorem repairUY_9 (t : Nat) : F (5487418196 + 123834728448*t) = (2743709098 + 61917364224*t) := by
  unfold F
  rw [if_pos (by omega : (5487418196 + 123834728448*t) % 2 = 0)]
  omega
theorem repairUY_10 (t : Nat) : F (2743709098 + 61917364224*t) = (1371854549 + 30958682112*t) := by
  unfold F
  rw [if_pos (by omega : (2743709098 + 61917364224*t) % 2 = 0)]
  omega
theorem repairUY (t : Nat) : iter 11 (Y (U t)) = (1371854549 + 30958682112*t) := by
  have h : (Y (U t)) = (34685902667 + 782757789696*t) := by simp only [U,K,X,Y] <;> omega
  rw [h]
  rw [iter,repairUY_0 t]
  rw [iter,repairUY_1 t]
  rw [iter,repairUY_2 t]
  rw [iter,repairUY_3 t]
  rw [iter,repairUY_4 t]
  rw [iter,repairUY_5 t]
  rw [iter,repairUY_6 t]
  rw [iter,repairUY_7 t]
  rw [iter,repairUY_8 t]
  rw [iter,repairUY_9 t]
  rw [iter,repairUY_10 t]
  rfl
theorem repairKY_0 (t : Nat) : F (1219426265 + 27518828544*t) = (1829139398 + 41278242816*t) := by
  unfold F
  rw [if_neg (by omega : (1219426265 + 27518828544*t) % 2 ≠ 0)]
  omega
theorem repairKY_1 (t : Nat) : F (1829139398 + 41278242816*t) = (914569699 + 20639121408*t) := by
  unfold F
  rw [if_pos (by omega : (1829139398 + 41278242816*t) % 2 = 0)]
  omega
theorem repairKY_2 (t : Nat) : F (914569699 + 20639121408*t) = (1371854549 + 30958682112*t) := by
  unfold F
  rw [if_neg (by omega : (914569699 + 20639121408*t) % 2 ≠ 0)]
  omega
theorem repairKY (t : Nat) : iter 3 (Y (K t)) = (1371854549 + 30958682112*t) := by
  have h : (Y (K t)) = (1219426265 + 27518828544*t) := by simp only [U,K,X,Y] <;> omega
  rw [h]
  rw [iter,repairKY_0 t]
  rw [iter,repairKY_1 t]
  rw [iter,repairKY_2 t]
  rfl

theorem repair (t : Nat) (hu : P (U t)) : P (K t) := by
  intro h
  have hx : C (X (U t)) := meet (show iter 1 (X (K t))=iter 9 (X (U t)) by rw [repairKX t,repairUX t]) h
  exact meet (show iter 11 (Y (U t))=iter 3 (Y (K t)) by rw [repairUY t,repairKY t]) (hu hx)


def weightS : List (Nat × Nat × Nat) → Nat → Nat
| [],_ => 1
| (m,r,w)::ss,n => max (if n%m = r then w else 1) (weightS ss n)
def sectors : List (Nat × Nat × Nat) := [(32,3,17179869184),(256,199,68719476736),(2048,341,557918780),(2048,1075,63472558907),(2048,7,16547492),(2048,13,15553),(2048,941,4962),(2048,21,72311),(2048,25,558428),(2048,1,13961946),(2048,27,563126),(2048,31,279369),(2048,33,709996),(2048,37,49710),(2048,39,8730),(2048,677,69052),(2048,29,92072),(2048,217,10952),(2048,1557,828889),(2048,43,22025),(6144,2097,21849),(165888,98353,1619),(18432,49,846179),(18432,12337,61373),(165888,6193,2158),(165888,24625,2158),(165888,43057,2158),(165888,61489,2158),(165888,79921,2158),(165888,116785,2158),(165888,135217,2158),(165888,153649,2158),(6144,55,8683),(55296,45111,1619),(55296,2103,736567),(55296,8247,736479),(55296,14391,736466),(55296,20535,736461),(55296,26679,736458),(55296,32823,736457),(55296,38967,736455),(55296,51255,736454),(2048,57,92616),(2048,69,5755),(2048,73,16386)]
def rank (n : Nat) := weightS sectors n * (2*n+1)

theorem wJ0 (t : Nat) : J t % 32 ≠ 3 := by unfold J; omega

theorem wJ1 (t : Nat) : J t % 256 ≠ 199 := by unfold J; omega

theorem wJ2 (t : Nat) : J t % 2048 ≠ 341 := by unfold J; omega

theorem wJ3 (t : Nat) : J t % 2048 ≠ 1075 := by unfold J; omega

theorem wJ4 (t : Nat) : J t % 2048 ≠ 7 := by unfold J; omega

theorem wJ5 (t : Nat) : J t % 2048 ≠ 13 := by unfold J; omega

theorem wJ6 (t : Nat) : J t % 2048 ≠ 941 := by unfold J; omega

theorem wJ7 (t : Nat) : J t % 2048 ≠ 21 := by unfold J; omega

theorem wJ8 (t : Nat) : J t % 2048 ≠ 25 := by unfold J; omega

theorem wJ9 (t : Nat) : J t % 2048 ≠ 1 := by unfold J; omega

theorem wJ10 (t : Nat) : J t % 2048 ≠ 27 := by unfold J; omega

theorem wJ11 (t : Nat) : J t % 2048 ≠ 31 := by unfold J; omega

theorem wJ12 (t : Nat) : J t % 2048 ≠ 33 := by unfold J; omega

theorem wJ13 (t : Nat) : J t % 2048 ≠ 37 := by unfold J; omega

theorem wJ14 (t : Nat) : J t % 2048 ≠ 39 := by unfold J; omega

theorem wJ15 (t : Nat) : J t % 2048 ≠ 677 := by unfold J; omega

theorem wJ16 (t : Nat) : J t % 2048 ≠ 29 := by unfold J; omega

theorem wJ17 (t : Nat) : J t % 2048 ≠ 217 := by unfold J; omega

theorem wJ18 (t : Nat) : J t % 2048 ≠ 1557 := by unfold J; omega

theorem wJ19 (t : Nat) : J t % 2048 ≠ 43 := by unfold J; omega

theorem wJ20 (t : Nat) : J t % 6144 ≠ 2097 := by unfold J; omega

theorem wJ21 (t : Nat) : J t % 165888 ≠ 98353 := by unfold J; omega

theorem wJ22 (t : Nat) : J t % 18432 ≠ 49 := by unfold J; omega

theorem wJ23 (t : Nat) : J t % 18432 ≠ 12337 := by unfold J; omega

theorem wJ24 (t : Nat) : J t % 165888 ≠ 6193 := by unfold J; omega

theorem wJ25 (t : Nat) : J t % 165888 ≠ 24625 := by unfold J; omega

theorem wJ26 (t : Nat) : J t % 165888 ≠ 43057 := by unfold J; omega

theorem wJ27 (t : Nat) : J t % 165888 ≠ 61489 := by unfold J; omega

theorem wJ28 (t : Nat) : J t % 165888 ≠ 79921 := by unfold J; omega

theorem wJ29 (t : Nat) : J t % 165888 ≠ 116785 := by unfold J; omega

theorem wJ30 (t : Nat) : J t % 165888 ≠ 135217 := by unfold J; omega

theorem wJ31 (t : Nat) : J t % 165888 ≠ 153649 := by unfold J; omega

theorem wJ32 (t : Nat) : J t % 6144 ≠ 55 := by unfold J; omega

theorem wJ33 (t : Nat) : J t % 55296 ≠ 45111 := by unfold J; omega

theorem wJ34 (t : Nat) : J t % 55296 ≠ 2103 := by unfold J; omega

theorem wJ35 (t : Nat) : J t % 55296 ≠ 8247 := by unfold J; omega

theorem wJ36 (t : Nat) : J t % 55296 ≠ 14391 := by unfold J; omega

theorem wJ37 (t : Nat) : J t % 55296 ≠ 20535 := by unfold J; omega

theorem wJ38 (t : Nat) : J t % 55296 ≠ 26679 := by unfold J; omega

theorem wJ39 (t : Nat) : J t % 55296 ≠ 32823 := by unfold J; omega

theorem wJ40 (t : Nat) : J t % 55296 ≠ 38967 := by unfold J; omega

theorem wJ41 (t : Nat) : J t % 55296 ≠ 51255 := by unfold J; omega

theorem wJ42 (t : Nat) : J t % 2048 ≠ 57 := by unfold J; omega

theorem wJ43 (t : Nat) : J t % 2048 ≠ 69 := by unfold J; omega

theorem wJ44 (t : Nat) : J t % 2048 ≠ 73 := by unfold J; omega

theorem weightJ (t : Nat) : weightS sectors (J t) = 1 := by
  simp [weightS, sectors, wJ0 t, wJ1 t, wJ2 t, wJ3 t, wJ4 t, wJ5 t, wJ6 t, wJ7 t, wJ8 t, wJ9 t, wJ10 t, wJ11 t, wJ12 t, wJ13 t, wJ14 t, wJ15 t, wJ16 t, wJ17 t, wJ18 t, wJ19 t, wJ20 t, wJ21 t, wJ22 t, wJ23 t, wJ24 t, wJ25 t, wJ26 t, wJ27 t, wJ28 t, wJ29 t, wJ30 t, wJ31 t, wJ32 t, wJ33 t, wJ34 t, wJ35 t, wJ36 t, wJ37 t, wJ38 t, wJ39 t, wJ40 t, wJ41 t, wJ42 t, wJ43 t, wJ44 t]

theorem wU0 (t : Nat) : U t % 32 ≠ 3 := by unfold U; omega

theorem wU1 (t : Nat) : U t % 256 ≠ 199 := by unfold U; omega

theorem wU2 (t : Nat) : U t % 2048 ≠ 341 := by unfold U; omega

theorem wU3 (t : Nat) : U t % 2048 ≠ 1075 := by unfold U; omega

theorem wU4 (t : Nat) : U t % 2048 ≠ 7 := by unfold U; omega

theorem wU5 (t : Nat) : U t % 2048 ≠ 13 := by unfold U; omega

theorem wU6 (t : Nat) : U t % 2048 ≠ 941 := by unfold U; omega

theorem wU7 (t : Nat) : U t % 2048 ≠ 21 := by unfold U; omega

theorem wU8 (t : Nat) : U t % 2048 ≠ 25 := by unfold U; omega

theorem wU9 (t : Nat) : U t % 2048 ≠ 1 := by unfold U; omega

theorem wU10 (t : Nat) : U t % 2048 ≠ 27 := by unfold U; omega

theorem wU11 (t : Nat) : U t % 2048 ≠ 31 := by unfold U; omega

theorem wU12 (t : Nat) : U t % 2048 ≠ 33 := by unfold U; omega

theorem wU13 (t : Nat) : U t % 2048 ≠ 37 := by unfold U; omega

theorem wU14 (t : Nat) : U t % 2048 ≠ 39 := by unfold U; omega

theorem wU15 (t : Nat) : U t % 2048 ≠ 677 := by unfold U; omega

theorem wU16 (t : Nat) : U t % 2048 ≠ 29 := by unfold U; omega

theorem wU17 (t : Nat) : U t % 2048 ≠ 217 := by unfold U; omega

theorem wU18 (t : Nat) : U t % 2048 ≠ 1557 := by unfold U; omega

theorem wU19 (t : Nat) : U t % 2048 ≠ 43 := by unfold U; omega

theorem wU20 (t : Nat) : U t % 6144 ≠ 2097 := by unfold U; omega

theorem wU21 (t : Nat) : U t % 165888 ≠ 98353 := by unfold U; omega

theorem wU22 (t : Nat) : U t % 18432 ≠ 49 := by unfold U; omega

theorem wU23 (t : Nat) : U t % 18432 ≠ 12337 := by unfold U; omega

theorem wU24 (t : Nat) : U t % 165888 ≠ 6193 := by unfold U; omega

theorem wU25 (t : Nat) : U t % 165888 ≠ 24625 := by unfold U; omega

theorem wU26 (t : Nat) : U t % 165888 ≠ 43057 := by unfold U; omega

theorem wU27 (t : Nat) : U t % 165888 ≠ 61489 := by unfold U; omega

theorem wU28 (t : Nat) : U t % 165888 ≠ 79921 := by unfold U; omega

theorem wU29 (t : Nat) : U t % 165888 ≠ 116785 := by unfold U; omega

theorem wU30 (t : Nat) : U t % 165888 ≠ 135217 := by unfold U; omega

theorem wU31 (t : Nat) : U t % 165888 ≠ 153649 := by unfold U; omega

theorem wU32 (t : Nat) : U t % 6144 ≠ 55 := by unfold U; omega

theorem wU33 (t : Nat) : U t % 55296 ≠ 45111 := by unfold U; omega

theorem wU34 (t : Nat) : U t % 55296 ≠ 2103 := by unfold U; omega

theorem wU35 (t : Nat) : U t % 55296 ≠ 8247 := by unfold U; omega

theorem wU36 (t : Nat) : U t % 55296 ≠ 14391 := by unfold U; omega

theorem wU37 (t : Nat) : U t % 55296 ≠ 20535 := by unfold U; omega

theorem wU38 (t : Nat) : U t % 55296 ≠ 26679 := by unfold U; omega

theorem wU39 (t : Nat) : U t % 55296 ≠ 32823 := by unfold U; omega

theorem wU40 (t : Nat) : U t % 55296 ≠ 38967 := by unfold U; omega

theorem wU41 (t : Nat) : U t % 55296 ≠ 51255 := by unfold U; omega

theorem wU42 (t : Nat) : U t % 2048 ≠ 57 := by unfold U; omega

theorem wU43 (t : Nat) : U t % 2048 ≠ 69 := by unfold U; omega

theorem wU44 (t : Nat) : U t % 2048 ≠ 73 := by unfold U; omega

theorem weightU (t : Nat) : weightS sectors (U t) = 1 := by
  simp [weightS, sectors, wU0 t, wU1 t, wU2 t, wU3 t, wU4 t, wU5 t, wU6 t, wU7 t, wU8 t, wU9 t, wU10 t, wU11 t, wU12 t, wU13 t, wU14 t, wU15 t, wU16 t, wU17 t, wU18 t, wU19 t, wU20 t, wU21 t, wU22 t, wU23 t, wU24 t, wU25 t, wU26 t, wU27 t, wU28 t, wU29 t, wU30 t, wU31 t, wU32 t, wU33 t, wU34 t, wU35 t, wU36 t, wU37 t, wU38 t, wU39 t, wU40 t, wU41 t, wU42 t, wU43 t, wU44 t]

theorem safeJ0 (t : Nat) : J t % 32 ≠ 3 := by unfold J; omega

theorem safeJ1 (t : Nat) : J t % 256 ≠ 199 := by unfold J; omega

theorem safeJ2 (t : Nat) : J t % 2048 ≠ 7 := by unfold J; omega

theorem safeJ3 (t : Nat) : J t % 2048 ≠ 13 := by unfold J; omega

theorem safeJ4 (t : Nat) : J t % 2048 ≠ 21 := by unfold J; omega

theorem safeJ5 (t : Nat) : J t % 2048 ≠ 25 := by unfold J; omega

theorem safeJ6 (t : Nat) : J t % 2048 ≠ 1 := by unfold J; omega

theorem safeJ7 (t : Nat) : J t % 2048 ≠ 27 := by unfold J; omega

theorem safeJ8 (t : Nat) : J t % 2048 ≠ 31 := by unfold J; omega

theorem safeJ9 (t : Nat) : J t % 2048 ≠ 33 := by unfold J; omega

theorem safeJ10 (t : Nat) : J t % 2048 ≠ 37 := by unfold J; omega

theorem safeJ11 (t : Nat) : J t % 2048 ≠ 39 := by unfold J; omega

theorem safeJ12 (t : Nat) : J t % 2048 ≠ 677 := by unfold J; omega

theorem safeJ13 (t : Nat) : J t % 2048 ≠ 29 := by unfold J; omega

theorem safeJ14 (t : Nat) : J t % 2048 ≠ 217 := by unfold J; omega

theorem safeJ15 (t : Nat) : J t % 2048 ≠ 1557 := by unfold J; omega

theorem safeJ16 (t : Nat) : J t % 2048 ≠ 43 := by unfold J; omega

theorem safeJ17 (t : Nat) : J t % 2048 ≠ 49 := by unfold J; omega

theorem safeJ18 (t : Nat) : J t % 2048 ≠ 55 := by unfold J; omega

theorem safeJ19 (t : Nat) : J t % 2048 ≠ 57 := by unfold J; omega

theorem safeJ20 (t : Nat) : J t % 2048 ≠ 69 := by unfold J; omega

theorem safeJ21 (t : Nat) : J t % 2048 ≠ 1137 := by unfold J; omega

theorem safeJ22 (t : Nat) : J t % 2048 ≠ 51 := by unfold J; omega

theorem safeJ23 (t : Nat) : J t % 2048 ≠ 1569 := by unfold J; omega

theorem safeJ24 (t : Nat) : J t % 2048 ≠ 2041 := by unfold J; omega

theorem safeJ25 (t : Nat) : J t % 2048 ≠ 555 := by unfold J; omega

theorem safeJ26 (t : Nat) : J t % 2048 ≠ 1239 := by unfold J; omega

theorem safeJ27 (t : Nat) : J t % 2048 ≠ 405 := by unfold J; omega

theorem safeJ28 (t : Nat) : J t % 2048 ≠ 829 := by unfold J; omega

theorem safeJ29 (t : Nat) : J t % 2048 ≠ 73 := by unfold J; omega

theorem safeJ30 (t : Nat) : J t % 2048 ≠ 341 := by unfold J; omega

theorem safeJ31 (t : Nat) : J t % 2048 ≠ 1075 := by unfold J; omega

theorem safeJ32 (t : Nat) : J t % 2 ≠ 0 := by unfold J; omega

theorem safeJ33 (t : Nat) : J t % 3 ≠ 2 := by unfold J; omega

theorem safeJ34 (t : Nat) : J t % 8192 ≠ 8191 := by unfold J; omega

theorem safeJ35 (t : Nat) : J t % 32 ≠ 15 := by unfold J; omega

theorem safeJ36 (t : Nat) : J t % 2048 ≠ 1585 := by unfold J; omega

theorem safeJ37 (t : Nat) : J t % 196608 ≠ 45 := by unfold J; omega

theorem safeJ38 (t : Nat) : J t % 128 ≠ 103 := by unfold J; omega

theorem safeJ39 (t : Nat) : J t % 54 ≠ 9 := by unfold J; omega

theorem safeJ40 (t : Nat) : J t % 256 ≠ 205 := by unfold J; omega

theorem safeJ41 (t : Nat) : J t % 512 ≠ 343 := by unfold J; omega

theorem safeJ42 (t : Nat) : J t % 2048 ≠ 443 := by unfold J; omega

theorem safeJ43 (t : Nat) : J t % 2048 ≠ 797 := by unfold J; omega

theorem safeJ44 (t : Nat) : J t % 2048 ≠ 1387 := by unfold J; omega

theorem safeJ45 (t : Nat) : J t % 2048 ≠ 1431 := by unfold J; omega

theorem safeJ46 (t : Nat) : J t % 2048 ≠ 1563 := by unfold J; omega

theorem safeJ47 (t : Nat) : J t % 2048 ≠ 1917 := by unfold J; omega

theorem safeJ48 (t : Nat) : J t % 2048 ≠ 683 := by unfold J; omega

theorem safeJ49 (t : Nat) : J t % 2048 ≠ 1365 := by unfold J; omega

theorem safeJ50 (t : Nat) : J t % 1179648 ≠ 771 := by unfold J; omega

theorem safeJ51 (t : Nat) : J t % 2048 ≠ 85 := by unfold J; omega

theorem safeJ52 (t : Nat) : J t % 2048 ≠ 1107 := by unfold J; omega

theorem safeJ53 (t : Nat) : J t % 132385253716506547464430530075860649840888177660547345416192 ≠ 21148618350218792143851444410721880484263869801721642818673 := by unfold J; omega

theorem safeU0 (t : Nat) : U t % 32 ≠ 3 := by unfold U; omega

theorem safeU1 (t : Nat) : U t % 256 ≠ 199 := by unfold U; omega

theorem safeU2 (t : Nat) : U t % 2048 ≠ 7 := by unfold U; omega

theorem safeU3 (t : Nat) : U t % 2048 ≠ 13 := by unfold U; omega

theorem safeU4 (t : Nat) : U t % 2048 ≠ 21 := by unfold U; omega

theorem safeU5 (t : Nat) : U t % 2048 ≠ 25 := by unfold U; omega

theorem safeU6 (t : Nat) : U t % 2048 ≠ 1 := by unfold U; omega

theorem safeU7 (t : Nat) : U t % 2048 ≠ 27 := by unfold U; omega

theorem safeU8 (t : Nat) : U t % 2048 ≠ 31 := by unfold U; omega

theorem safeU9 (t : Nat) : U t % 2048 ≠ 33 := by unfold U; omega

theorem safeU10 (t : Nat) : U t % 2048 ≠ 37 := by unfold U; omega

theorem safeU11 (t : Nat) : U t % 2048 ≠ 39 := by unfold U; omega

theorem safeU12 (t : Nat) : U t % 2048 ≠ 677 := by unfold U; omega

theorem safeU13 (t : Nat) : U t % 2048 ≠ 29 := by unfold U; omega

theorem safeU14 (t : Nat) : U t % 2048 ≠ 217 := by unfold U; omega

theorem safeU15 (t : Nat) : U t % 2048 ≠ 1557 := by unfold U; omega

theorem safeU16 (t : Nat) : U t % 2048 ≠ 43 := by unfold U; omega

theorem safeU17 (t : Nat) : U t % 2048 ≠ 49 := by unfold U; omega

theorem safeU18 (t : Nat) : U t % 2048 ≠ 55 := by unfold U; omega

theorem safeU19 (t : Nat) : U t % 2048 ≠ 57 := by unfold U; omega

theorem safeU20 (t : Nat) : U t % 2048 ≠ 69 := by unfold U; omega

theorem safeU21 (t : Nat) : U t % 2048 ≠ 1137 := by unfold U; omega

theorem safeU22 (t : Nat) : U t % 2048 ≠ 51 := by unfold U; omega

theorem safeU23 (t : Nat) : U t % 2048 ≠ 1569 := by unfold U; omega

theorem safeU24 (t : Nat) : U t % 2048 ≠ 2041 := by unfold U; omega

theorem safeU25 (t : Nat) : U t % 2048 ≠ 555 := by unfold U; omega

theorem safeU26 (t : Nat) : U t % 2048 ≠ 1239 := by unfold U; omega

theorem safeU27 (t : Nat) : U t % 2048 ≠ 405 := by unfold U; omega

theorem safeU28 (t : Nat) : U t % 2048 ≠ 829 := by unfold U; omega

theorem safeU29 (t : Nat) : U t % 2048 ≠ 73 := by unfold U; omega

theorem safeU30 (t : Nat) : U t % 2048 ≠ 341 := by unfold U; omega

theorem safeU31 (t : Nat) : U t % 2048 ≠ 1075 := by unfold U; omega

theorem safeU32 (t : Nat) : U t % 2 ≠ 0 := by unfold U; omega

theorem safeU33 (t : Nat) : U t % 3 ≠ 2 := by unfold U; omega

theorem safeU34 (t : Nat) : U t % 8192 ≠ 8191 := by unfold U; omega

theorem safeU35 (t : Nat) : U t % 32 ≠ 15 := by unfold U; omega

theorem safeU36 (t : Nat) : U t % 2048 ≠ 1585 := by unfold U; omega

theorem safeU37 (t : Nat) : U t % 196608 ≠ 45 := by unfold U; omega

theorem safeU38 (t : Nat) : U t % 128 ≠ 103 := by unfold U; omega

theorem safeU39 (t : Nat) : U t % 54 ≠ 9 := by unfold U; omega

theorem safeU40 (t : Nat) : U t % 256 ≠ 205 := by unfold U; omega

theorem safeU41 (t : Nat) : U t % 512 ≠ 343 := by unfold U; omega

theorem safeU42 (t : Nat) : U t % 2048 ≠ 443 := by unfold U; omega

theorem safeU43 (t : Nat) : U t % 2048 ≠ 797 := by unfold U; omega

theorem safeU44 (t : Nat) : U t % 2048 ≠ 1387 := by unfold U; omega

theorem safeU45 (t : Nat) : U t % 2048 ≠ 1431 := by unfold U; omega

theorem safeU46 (t : Nat) : U t % 2048 ≠ 1563 := by unfold U; omega

theorem safeU47 (t : Nat) : U t % 2048 ≠ 1917 := by unfold U; omega

theorem safeU48 (t : Nat) : U t % 2048 ≠ 683 := by unfold U; omega

theorem safeU49 (t : Nat) : U t % 2048 ≠ 1365 := by unfold U; omega

theorem safeU50 (t : Nat) : U t % 1179648 ≠ 771 := by unfold U; omega

theorem safeU51 (t : Nat) : U t % 2048 ≠ 85 := by unfold U; omega

theorem safeU52 (t : Nat) : U t % 2048 ≠ 1107 := by unfold U; omega

theorem safeU53 (t : Nat) : U t % 132385253716506547464430530075860649840888177660547345416192 ≠ 21148618350218792143851444410721880484263869801721642818673 := by unfold U; omega


theorem portable (t : Nat) (hj : P (J t)) (hu : P (U t)) : C (48*DP t+2-6) → C (48*DP t+2) := by
  intro h
  have ha : C (18*DP t-1) := meet (show iter 3 (48*DP t+2-6)=iter 0 (18*DP t-1) by rw [left t]; simp [iter,DP] <;> omega) h
  have hyj := hj (meet (show iter 4 (18*DP t-1)=iter 27 (X (J t)) by rw [pa t,pjx t]) ha)
  have hyk := repair t hu (meet (show iter 19 (Y (J t))=iter 14 (X (K t)) by rw [pjy t,pkx t]) hyj)
  have hb : C (18*DP t+1) := meet (show iter 18 (Y (K t))=iter 0 (18*DP t+1) by rw [pky t]; simp [iter,DP] <;> omega) hyk
  exact meet (show iter 0 (18*DP t+1)=iter 3 (48*DP t+2) by rw [right t]; simp [iter,DP] <;> omega) hb

theorem weight_pos (ss : List (Nat × Nat × Nat)) (n : Nat) : 1 ≤ weightS ss n := by
  induction ss with
  | nil => simp [weightS]
  | cons a xs ih =>
    rcases a with ⟨m,r,w⟩
    simp only [weightS]
    omega

theorem budgetJ (t org : Nat) (h : 15000*DP t ≤ org) : 4096*rank (J t)<729*rank org := by
  have h1 := weight_pos sectors org
  have h2 : 2*org+1 ≤ weightS sectors org*(2*org+1) := by
    simpa using Nat.mul_le_mul_right (2*org+1) h1
  unfold rank
  rw [weightJ]
  unfold J DP at *
  omega

theorem budgetU (t org : Nat) (h : 15000*DP t ≤ org) : 4096*rank (U t)<729*rank org := by
  have h1 := weight_pos sectors org
  have h2 : 2*org+1 ≤ weightS sectors org*(2*org+1) := by
    simpa using Nat.mul_le_mul_right (2*org+1) h1
  unfold rank
  rw [weightU]
  unfold U DP at *
  omega

inductive Trail : Nat → Nat → Prop
 | stop (s : Nat) : Trail s s
 | step28 (q r : Nat) : Trail (26+27*q) r → Trail (28+32*q) r
 | step29 (q r : Nat) : Trail (26+27*q) r → Trail (29+32*q) r

theorem trail_le {s r : Nat} (h : Trail s r) : r ≤ s := by
  induction h with
  | stop s => omega
  | step28 q r _ ih => omega
  | step29 q r _ ih => omega

theorem trail_mod3 {s r : Nat} (h : Trail s r) (hs : s%3=2) : r%3=2 := by
  induction h with
  | stop s => exact hs
  | step28 q r _ ih => exact ih (by omega)
  | step29 q r _ ih => exact ih (by omega)

theorem trail_mod27 {s r : Nat} (h : Trail s r) (hs : s%27=26) : r%27=26 := by
  induction h with
  | stop s => exact hs
  | step28 q r _ ih => exact ih (by omega)
  | step29 q r _ ih => exact ih (by omega)

theorem trail_sound {s r : Nat} (h : Trail s r) :
    (C (s-6) ↔ C (r-6)) ∧ (C s ↔ C r) := by
  induction h with
  | stop s => exact ⟨Iff.rfl,Iff.rfl⟩
  | step28 q r _ ih =>
    have l := shift 5 (28+32*q-6)
    have rr := shift 5 (28+32*q)
    rw [block28L q] at l
    rw [block28R q] at rr
    have e : 20+27*q=26+27*q-6 := by omega
    rw [e] at l
    exact ⟨l.symm.trans ih.1,rr.symm.trans ih.2⟩
  | step29 q r _ ih =>
    have l := shift 5 (29+32*q-6)
    have rr := shift 5 (29+32*q)
    rw [block29L q] at l
    rw [block29R q] at rr
    have e : 20+27*q=26+27*q-6 := by omega
    rw [e] at l
    exact ⟨l.symm.trans ih.1,rr.symm.trans ih.2⟩


#print axioms portable
#print axioms trail_sound
#print axioms budgetJ
#print axioms budgetU
end NexoGapSixNeighbor
