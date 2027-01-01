import Lean
namespace NexoGapSixPortable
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


def DP (t : Nat) := (20892286976 + 34828517376*t)
def J (t : Nat) := (53423931005965 + 89060441849856*t)
def K (t : Nat) := (556499281311 + 927712935936*t)
theorem left_0 (t : Nat) : F (1002829774844 + 1671768834048*t) = (501414887422 + 835884417024*t) := by
  unfold F
  rw [if_pos (by omega : (1002829774844 + 1671768834048*t) % 2 = 0)]
  omega
theorem left_1 (t : Nat) : F (501414887422 + 835884417024*t) = (250707443711 + 417942208512*t) := by
  unfold F
  rw [if_pos (by omega : (501414887422 + 835884417024*t) % 2 = 0)]
  omega
theorem left_2 (t : Nat) : F (250707443711 + 417942208512*t) = (376061165567 + 626913312768*t) := by
  unfold F
  rw [if_neg (by omega : (250707443711 + 417942208512*t) % 2 ≠ 0)]
  omega
theorem left (t : Nat) : iter 3 (48*DP t+2-6) = (376061165567 + 626913312768*t) := by
  have h : (48*DP t+2-6) = (1002829774844 + 1671768834048*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
  rw [h]
  rw [iter,left_0 t]
  rw [iter,left_1 t]
  rw [iter,left_2 t]
  rfl
theorem right_0 (t : Nat) : F (1002829774850 + 1671768834048*t) = (501414887425 + 835884417024*t) := by
  unfold F
  rw [if_pos (by omega : (1002829774850 + 1671768834048*t) % 2 = 0)]
  omega
theorem right_1 (t : Nat) : F (501414887425 + 835884417024*t) = (752122331138 + 1253826625536*t) := by
  unfold F
  rw [if_neg (by omega : (501414887425 + 835884417024*t) % 2 ≠ 0)]
  omega
theorem right_2 (t : Nat) : F (752122331138 + 1253826625536*t) = (376061165569 + 626913312768*t) := by
  unfold F
  rw [if_pos (by omega : (752122331138 + 1253826625536*t) % 2 = 0)]
  omega
theorem right (t : Nat) : iter 3 (48*DP t+2) = (376061165569 + 626913312768*t) := by
  have h : (48*DP t+2) = (1002829774850 + 1671768834048*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
  rw [h]
  rw [iter,right_0 t]
  rw [iter,right_1 t]
  rw [iter,right_2 t]
  rfl
theorem pa_0 (t : Nat) : F (376061165567 + 626913312768*t) = (564091748351 + 940369969152*t) := by
  unfold F
  rw [if_neg (by omega : (376061165567 + 626913312768*t) % 2 ≠ 0)]
  omega
theorem pa_1 (t : Nat) : F (564091748351 + 940369969152*t) = (846137622527 + 1410554953728*t) := by
  unfold F
  rw [if_neg (by omega : (564091748351 + 940369969152*t) % 2 ≠ 0)]
  omega
theorem pa_2 (t : Nat) : F (846137622527 + 1410554953728*t) = (1269206433791 + 2115832430592*t) := by
  unfold F
  rw [if_neg (by omega : (846137622527 + 1410554953728*t) % 2 ≠ 0)]
  omega
theorem pa_3 (t : Nat) : F (1269206433791 + 2115832430592*t) = (1903809650687 + 3173748645888*t) := by
  unfold F
  rw [if_neg (by omega : (1269206433791 + 2115832430592*t) % 2 ≠ 0)]
  omega
theorem pa (t : Nat) : iter 4 (18*DP t-1) = (1903809650687 + 3173748645888*t) := by
  have h : (18*DP t-1) = (376061165567 + 626913312768*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
  rw [h]
  rw [iter,pa_0 t]
  rw [iter,pa_1 t]
  rw [iter,pa_2 t]
  rw [iter,pa_3 t]
  rfl
theorem pjx_0 (t : Nat) : F (160271793017897 + 267181325549568*t) = (240407689526846 + 400771988324352*t) := by
  unfold F
  rw [if_neg (by omega : (160271793017897 + 267181325549568*t) % 2 ≠ 0)]
  omega
theorem pjx_1 (t : Nat) : F (240407689526846 + 400771988324352*t) = (120203844763423 + 200385994162176*t) := by
  unfold F
  rw [if_pos (by omega : (240407689526846 + 400771988324352*t) % 2 = 0)]
  omega
theorem pjx_2 (t : Nat) : F (120203844763423 + 200385994162176*t) = (180305767145135 + 300578991243264*t) := by
  unfold F
  rw [if_neg (by omega : (120203844763423 + 200385994162176*t) % 2 ≠ 0)]
  omega
theorem pjx_3 (t : Nat) : F (180305767145135 + 300578991243264*t) = (270458650717703 + 450868486864896*t) := by
  unfold F
  rw [if_neg (by omega : (180305767145135 + 300578991243264*t) % 2 ≠ 0)]
  omega
theorem pjx_4 (t : Nat) : F (270458650717703 + 450868486864896*t) = (405687976076555 + 676302730297344*t) := by
  unfold F
  rw [if_neg (by omega : (270458650717703 + 450868486864896*t) % 2 ≠ 0)]
  omega
theorem pjx_5 (t : Nat) : F (405687976076555 + 676302730297344*t) = (608531964114833 + 1014454095446016*t) := by
  unfold F
  rw [if_neg (by omega : (405687976076555 + 676302730297344*t) % 2 ≠ 0)]
  omega
theorem pjx_6 (t : Nat) : F (608531964114833 + 1014454095446016*t) = (912797946172250 + 1521681143169024*t) := by
  unfold F
  rw [if_neg (by omega : (608531964114833 + 1014454095446016*t) % 2 ≠ 0)]
  omega
theorem pjx_7 (t : Nat) : F (912797946172250 + 1521681143169024*t) = (456398973086125 + 760840571584512*t) := by
  unfold F
  rw [if_pos (by omega : (912797946172250 + 1521681143169024*t) % 2 = 0)]
  omega
theorem pjx_8 (t : Nat) : F (456398973086125 + 760840571584512*t) = (684598459629188 + 1141260857376768*t) := by
  unfold F
  rw [if_neg (by omega : (456398973086125 + 760840571584512*t) % 2 ≠ 0)]
  omega
theorem pjx_9 (t : Nat) : F (684598459629188 + 1141260857376768*t) = (342299229814594 + 570630428688384*t) := by
  unfold F
  rw [if_pos (by omega : (684598459629188 + 1141260857376768*t) % 2 = 0)]
  omega
theorem pjx_10 (t : Nat) : F (342299229814594 + 570630428688384*t) = (171149614907297 + 285315214344192*t) := by
  unfold F
  rw [if_pos (by omega : (342299229814594 + 570630428688384*t) % 2 = 0)]
  omega
theorem pjx_11 (t : Nat) : F (171149614907297 + 285315214344192*t) = (256724422360946 + 427972821516288*t) := by
  unfold F
  rw [if_neg (by omega : (171149614907297 + 285315214344192*t) % 2 ≠ 0)]
  omega
theorem pjx_12 (t : Nat) : F (256724422360946 + 427972821516288*t) = (128362211180473 + 213986410758144*t) := by
  unfold F
  rw [if_pos (by omega : (256724422360946 + 427972821516288*t) % 2 = 0)]
  omega
theorem pjx_13 (t : Nat) : F (128362211180473 + 213986410758144*t) = (192543316770710 + 320979616137216*t) := by
  unfold F
  rw [if_neg (by omega : (128362211180473 + 213986410758144*t) % 2 ≠ 0)]
  omega
theorem pjx_14 (t : Nat) : F (192543316770710 + 320979616137216*t) = (96271658385355 + 160489808068608*t) := by
  unfold F
  rw [if_pos (by omega : (192543316770710 + 320979616137216*t) % 2 = 0)]
  omega
theorem pjx_15 (t : Nat) : F (96271658385355 + 160489808068608*t) = (144407487578033 + 240734712102912*t) := by
  unfold F
  rw [if_neg (by omega : (96271658385355 + 160489808068608*t) % 2 ≠ 0)]
  omega
theorem pjx_16 (t : Nat) : F (144407487578033 + 240734712102912*t) = (216611231367050 + 361102068154368*t) := by
  unfold F
  rw [if_neg (by omega : (144407487578033 + 240734712102912*t) % 2 ≠ 0)]
  omega
theorem pjx_17 (t : Nat) : F (216611231367050 + 361102068154368*t) = (108305615683525 + 180551034077184*t) := by
  unfold F
  rw [if_pos (by omega : (216611231367050 + 361102068154368*t) % 2 = 0)]
  omega
theorem pjx_18 (t : Nat) : F (108305615683525 + 180551034077184*t) = (162458423525288 + 270826551115776*t) := by
  unfold F
  rw [if_neg (by omega : (108305615683525 + 180551034077184*t) % 2 ≠ 0)]
  omega
theorem pjx_19 (t : Nat) : F (162458423525288 + 270826551115776*t) = (81229211762644 + 135413275557888*t) := by
  unfold F
  rw [if_pos (by omega : (162458423525288 + 270826551115776*t) % 2 = 0)]
  omega
theorem pjx_20 (t : Nat) : F (81229211762644 + 135413275557888*t) = (40614605881322 + 67706637778944*t) := by
  unfold F
  rw [if_pos (by omega : (81229211762644 + 135413275557888*t) % 2 = 0)]
  omega
theorem pjx_21 (t : Nat) : F (40614605881322 + 67706637778944*t) = (20307302940661 + 33853318889472*t) := by
  unfold F
  rw [if_pos (by omega : (40614605881322 + 67706637778944*t) % 2 = 0)]
  omega
theorem pjx_22 (t : Nat) : F (20307302940661 + 33853318889472*t) = (30460954410992 + 50779978334208*t) := by
  unfold F
  rw [if_neg (by omega : (20307302940661 + 33853318889472*t) % 2 ≠ 0)]
  omega
theorem pjx_23 (t : Nat) : F (30460954410992 + 50779978334208*t) = (15230477205496 + 25389989167104*t) := by
  unfold F
  rw [if_pos (by omega : (30460954410992 + 50779978334208*t) % 2 = 0)]
  omega
theorem pjx_24 (t : Nat) : F (15230477205496 + 25389989167104*t) = (7615238602748 + 12694994583552*t) := by
  unfold F
  rw [if_pos (by omega : (15230477205496 + 25389989167104*t) % 2 = 0)]
  omega
theorem pjx_25 (t : Nat) : F (7615238602748 + 12694994583552*t) = (3807619301374 + 6347497291776*t) := by
  unfold F
  rw [if_pos (by omega : (7615238602748 + 12694994583552*t) % 2 = 0)]
  omega
theorem pjx_26 (t : Nat) : F (3807619301374 + 6347497291776*t) = (1903809650687 + 3173748645888*t) := by
  unfold F
  rw [if_pos (by omega : (3807619301374 + 6347497291776*t) % 2 = 0)]
  omega
theorem pjx (t : Nat) : iter 27 (X (J t)) = (1903809650687 + 3173748645888*t) := by
  have h : (X (J t)) = (160271793017897 + 267181325549568*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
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
theorem pjy_0 (t : Nat) : F (1442446137161075 + 2404631929946112*t) = (2163669205741613 + 3606947894919168*t) := by
  unfold F
  rw [if_neg (by omega : (1442446137161075 + 2404631929946112*t) % 2 ≠ 0)]
  omega
theorem pjy_1 (t : Nat) : F (2163669205741613 + 3606947894919168*t) = (3245503808612420 + 5410421842378752*t) := by
  unfold F
  rw [if_neg (by omega : (2163669205741613 + 3606947894919168*t) % 2 ≠ 0)]
  omega
theorem pjy_2 (t : Nat) : F (3245503808612420 + 5410421842378752*t) = (1622751904306210 + 2705210921189376*t) := by
  unfold F
  rw [if_pos (by omega : (3245503808612420 + 5410421842378752*t) % 2 = 0)]
  omega
theorem pjy_3 (t : Nat) : F (1622751904306210 + 2705210921189376*t) = (811375952153105 + 1352605460594688*t) := by
  unfold F
  rw [if_pos (by omega : (1622751904306210 + 2705210921189376*t) % 2 = 0)]
  omega
theorem pjy_4 (t : Nat) : F (811375952153105 + 1352605460594688*t) = (1217063928229658 + 2028908190892032*t) := by
  unfold F
  rw [if_neg (by omega : (811375952153105 + 1352605460594688*t) % 2 ≠ 0)]
  omega
theorem pjy_5 (t : Nat) : F (1217063928229658 + 2028908190892032*t) = (608531964114829 + 1014454095446016*t) := by
  unfold F
  rw [if_pos (by omega : (1217063928229658 + 2028908190892032*t) % 2 = 0)]
  omega
theorem pjy_6 (t : Nat) : F (608531964114829 + 1014454095446016*t) = (912797946172244 + 1521681143169024*t) := by
  unfold F
  rw [if_neg (by omega : (608531964114829 + 1014454095446016*t) % 2 ≠ 0)]
  omega
theorem pjy_7 (t : Nat) : F (912797946172244 + 1521681143169024*t) = (456398973086122 + 760840571584512*t) := by
  unfold F
  rw [if_pos (by omega : (912797946172244 + 1521681143169024*t) % 2 = 0)]
  omega
theorem pjy_8 (t : Nat) : F (456398973086122 + 760840571584512*t) = (228199486543061 + 380420285792256*t) := by
  unfold F
  rw [if_pos (by omega : (456398973086122 + 760840571584512*t) % 2 = 0)]
  omega
theorem pjy_9 (t : Nat) : F (228199486543061 + 380420285792256*t) = (342299229814592 + 570630428688384*t) := by
  unfold F
  rw [if_neg (by omega : (228199486543061 + 380420285792256*t) % 2 ≠ 0)]
  omega
theorem pjy_10 (t : Nat) : F (342299229814592 + 570630428688384*t) = (171149614907296 + 285315214344192*t) := by
  unfold F
  rw [if_pos (by omega : (342299229814592 + 570630428688384*t) % 2 = 0)]
  omega
theorem pjy_11 (t : Nat) : F (171149614907296 + 285315214344192*t) = (85574807453648 + 142657607172096*t) := by
  unfold F
  rw [if_pos (by omega : (171149614907296 + 285315214344192*t) % 2 = 0)]
  omega
theorem pjy_12 (t : Nat) : F (85574807453648 + 142657607172096*t) = (42787403726824 + 71328803586048*t) := by
  unfold F
  rw [if_pos (by omega : (85574807453648 + 142657607172096*t) % 2 = 0)]
  omega
theorem pjy_13 (t : Nat) : F (42787403726824 + 71328803586048*t) = (21393701863412 + 35664401793024*t) := by
  unfold F
  rw [if_pos (by omega : (42787403726824 + 71328803586048*t) % 2 = 0)]
  omega
theorem pjy_14 (t : Nat) : F (21393701863412 + 35664401793024*t) = (10696850931706 + 17832200896512*t) := by
  unfold F
  rw [if_pos (by omega : (21393701863412 + 35664401793024*t) % 2 = 0)]
  omega
theorem pjy_15 (t : Nat) : F (10696850931706 + 17832200896512*t) = (5348425465853 + 8916100448256*t) := by
  unfold F
  rw [if_pos (by omega : (10696850931706 + 17832200896512*t) % 2 = 0)]
  omega
theorem pjy_16 (t : Nat) : F (5348425465853 + 8916100448256*t) = (8022638198780 + 13374150672384*t) := by
  unfold F
  rw [if_neg (by omega : (5348425465853 + 8916100448256*t) % 2 ≠ 0)]
  omega
theorem pjy_17 (t : Nat) : F (8022638198780 + 13374150672384*t) = (4011319099390 + 6687075336192*t) := by
  unfold F
  rw [if_pos (by omega : (8022638198780 + 13374150672384*t) % 2 = 0)]
  omega
theorem pjy_18 (t : Nat) : F (4011319099390 + 6687075336192*t) = (2005659549695 + 3343537668096*t) := by
  unfold F
  rw [if_pos (by omega : (4011319099390 + 6687075336192*t) % 2 = 0)]
  omega
theorem pjy (t : Nat) : iter 19 (Y (J t)) = (2005659549695 + 3343537668096*t) := by
  have h : (Y (J t)) = (1442446137161075 + 2404631929946112*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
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
theorem pkx_0 (t : Nat) : F (1669497843935 + 2783138807808*t) = (2504246765903 + 4174708211712*t) := by
  unfold F
  rw [if_neg (by omega : (1669497843935 + 2783138807808*t) % 2 ≠ 0)]
  omega
theorem pkx_1 (t : Nat) : F (2504246765903 + 4174708211712*t) = (3756370148855 + 6262062317568*t) := by
  unfold F
  rw [if_neg (by omega : (2504246765903 + 4174708211712*t) % 2 ≠ 0)]
  omega
theorem pkx_2 (t : Nat) : F (3756370148855 + 6262062317568*t) = (5634555223283 + 9393093476352*t) := by
  unfold F
  rw [if_neg (by omega : (3756370148855 + 6262062317568*t) % 2 ≠ 0)]
  omega
theorem pkx_3 (t : Nat) : F (5634555223283 + 9393093476352*t) = (8451832834925 + 14089640214528*t) := by
  unfold F
  rw [if_neg (by omega : (5634555223283 + 9393093476352*t) % 2 ≠ 0)]
  omega
theorem pkx_4 (t : Nat) : F (8451832834925 + 14089640214528*t) = (12677749252388 + 21134460321792*t) := by
  unfold F
  rw [if_neg (by omega : (8451832834925 + 14089640214528*t) % 2 ≠ 0)]
  omega
theorem pkx_5 (t : Nat) : F (12677749252388 + 21134460321792*t) = (6338874626194 + 10567230160896*t) := by
  unfold F
  rw [if_pos (by omega : (12677749252388 + 21134460321792*t) % 2 = 0)]
  omega
theorem pkx_6 (t : Nat) : F (6338874626194 + 10567230160896*t) = (3169437313097 + 5283615080448*t) := by
  unfold F
  rw [if_pos (by omega : (6338874626194 + 10567230160896*t) % 2 = 0)]
  omega
theorem pkx_7 (t : Nat) : F (3169437313097 + 5283615080448*t) = (4754155969646 + 7925422620672*t) := by
  unfold F
  rw [if_neg (by omega : (3169437313097 + 5283615080448*t) % 2 ≠ 0)]
  omega
theorem pkx_8 (t : Nat) : F (4754155969646 + 7925422620672*t) = (2377077984823 + 3962711310336*t) := by
  unfold F
  rw [if_pos (by omega : (4754155969646 + 7925422620672*t) % 2 = 0)]
  omega
theorem pkx_9 (t : Nat) : F (2377077984823 + 3962711310336*t) = (3565616977235 + 5944066965504*t) := by
  unfold F
  rw [if_neg (by omega : (2377077984823 + 3962711310336*t) % 2 ≠ 0)]
  omega
theorem pkx_10 (t : Nat) : F (3565616977235 + 5944066965504*t) = (5348425465853 + 8916100448256*t) := by
  unfold F
  rw [if_neg (by omega : (3565616977235 + 5944066965504*t) % 2 ≠ 0)]
  omega
theorem pkx_11 (t : Nat) : F (5348425465853 + 8916100448256*t) = (8022638198780 + 13374150672384*t) := by
  unfold F
  rw [if_neg (by omega : (5348425465853 + 8916100448256*t) % 2 ≠ 0)]
  omega
theorem pkx_12 (t : Nat) : F (8022638198780 + 13374150672384*t) = (4011319099390 + 6687075336192*t) := by
  unfold F
  rw [if_pos (by omega : (8022638198780 + 13374150672384*t) % 2 = 0)]
  omega
theorem pkx_13 (t : Nat) : F (4011319099390 + 6687075336192*t) = (2005659549695 + 3343537668096*t) := by
  unfold F
  rw [if_pos (by omega : (4011319099390 + 6687075336192*t) % 2 = 0)]
  omega
theorem pkx (t : Nat) : iter 14 (X (K t)) = (2005659549695 + 3343537668096*t) := by
  have h : (X (K t)) = (1669497843935 + 2783138807808*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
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
theorem pky_0 (t : Nat) : F (15025480595417 + 25048249270272*t) = (22538220893126 + 37572373905408*t) := by
  unfold F
  rw [if_neg (by omega : (15025480595417 + 25048249270272*t) % 2 ≠ 0)]
  omega
theorem pky_1 (t : Nat) : F (22538220893126 + 37572373905408*t) = (11269110446563 + 18786186952704*t) := by
  unfold F
  rw [if_pos (by omega : (22538220893126 + 37572373905408*t) % 2 = 0)]
  omega
theorem pky_2 (t : Nat) : F (11269110446563 + 18786186952704*t) = (16903665669845 + 28179280429056*t) := by
  unfold F
  rw [if_neg (by omega : (11269110446563 + 18786186952704*t) % 2 ≠ 0)]
  omega
theorem pky_3 (t : Nat) : F (16903665669845 + 28179280429056*t) = (25355498504768 + 42268920643584*t) := by
  unfold F
  rw [if_neg (by omega : (16903665669845 + 28179280429056*t) % 2 ≠ 0)]
  omega
theorem pky_4 (t : Nat) : F (25355498504768 + 42268920643584*t) = (12677749252384 + 21134460321792*t) := by
  unfold F
  rw [if_pos (by omega : (25355498504768 + 42268920643584*t) % 2 = 0)]
  omega
theorem pky_5 (t : Nat) : F (12677749252384 + 21134460321792*t) = (6338874626192 + 10567230160896*t) := by
  unfold F
  rw [if_pos (by omega : (12677749252384 + 21134460321792*t) % 2 = 0)]
  omega
theorem pky_6 (t : Nat) : F (6338874626192 + 10567230160896*t) = (3169437313096 + 5283615080448*t) := by
  unfold F
  rw [if_pos (by omega : (6338874626192 + 10567230160896*t) % 2 = 0)]
  omega
theorem pky_7 (t : Nat) : F (3169437313096 + 5283615080448*t) = (1584718656548 + 2641807540224*t) := by
  unfold F
  rw [if_pos (by omega : (3169437313096 + 5283615080448*t) % 2 = 0)]
  omega
theorem pky_8 (t : Nat) : F (1584718656548 + 2641807540224*t) = (792359328274 + 1320903770112*t) := by
  unfold F
  rw [if_pos (by omega : (1584718656548 + 2641807540224*t) % 2 = 0)]
  omega
theorem pky_9 (t : Nat) : F (792359328274 + 1320903770112*t) = (396179664137 + 660451885056*t) := by
  unfold F
  rw [if_pos (by omega : (792359328274 + 1320903770112*t) % 2 = 0)]
  omega
theorem pky_10 (t : Nat) : F (396179664137 + 660451885056*t) = (594269496206 + 990677827584*t) := by
  unfold F
  rw [if_neg (by omega : (396179664137 + 660451885056*t) % 2 ≠ 0)]
  omega
theorem pky_11 (t : Nat) : F (594269496206 + 990677827584*t) = (297134748103 + 495338913792*t) := by
  unfold F
  rw [if_pos (by omega : (594269496206 + 990677827584*t) % 2 = 0)]
  omega
theorem pky_12 (t : Nat) : F (297134748103 + 495338913792*t) = (445702122155 + 743008370688*t) := by
  unfold F
  rw [if_neg (by omega : (297134748103 + 495338913792*t) % 2 ≠ 0)]
  omega
theorem pky_13 (t : Nat) : F (445702122155 + 743008370688*t) = (668553183233 + 1114512556032*t) := by
  unfold F
  rw [if_neg (by omega : (445702122155 + 743008370688*t) % 2 ≠ 0)]
  omega
theorem pky_14 (t : Nat) : F (668553183233 + 1114512556032*t) = (1002829774850 + 1671768834048*t) := by
  unfold F
  rw [if_neg (by omega : (668553183233 + 1114512556032*t) % 2 ≠ 0)]
  omega
theorem pky_15 (t : Nat) : F (1002829774850 + 1671768834048*t) = (501414887425 + 835884417024*t) := by
  unfold F
  rw [if_pos (by omega : (1002829774850 + 1671768834048*t) % 2 = 0)]
  omega
theorem pky_16 (t : Nat) : F (501414887425 + 835884417024*t) = (752122331138 + 1253826625536*t) := by
  unfold F
  rw [if_neg (by omega : (501414887425 + 835884417024*t) % 2 ≠ 0)]
  omega
theorem pky_17 (t : Nat) : F (752122331138 + 1253826625536*t) = (376061165569 + 626913312768*t) := by
  unfold F
  rw [if_pos (by omega : (752122331138 + 1253826625536*t) % 2 = 0)]
  omega
theorem pky (t : Nat) : iter 18 (Y (K t)) = (376061165569 + 626913312768*t) := by
  have h : (Y (K t)) = (15025480595417 + 25048249270272*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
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

theorem wK0 (t : Nat) : K t % 32 ≠ 3 := by unfold K; omega

theorem wK1 (t : Nat) : K t % 256 ≠ 199 := by unfold K; omega

theorem wK2 (t : Nat) : K t % 2048 ≠ 341 := by unfold K; omega

theorem wK3 (t : Nat) : K t % 2048 ≠ 1075 := by unfold K; omega

theorem wK4 (t : Nat) : K t % 2048 ≠ 7 := by unfold K; omega

theorem wK5 (t : Nat) : K t % 2048 ≠ 13 := by unfold K; omega

theorem wK6 (t : Nat) : K t % 2048 ≠ 941 := by unfold K; omega

theorem wK7 (t : Nat) : K t % 2048 ≠ 21 := by unfold K; omega

theorem wK8 (t : Nat) : K t % 2048 ≠ 25 := by unfold K; omega

theorem wK9 (t : Nat) : K t % 2048 ≠ 1 := by unfold K; omega

theorem wK10 (t : Nat) : K t % 2048 ≠ 27 := by unfold K; omega

theorem wK11 (t : Nat) : K t % 2048 ≠ 31 := by unfold K; omega

theorem wK12 (t : Nat) : K t % 2048 ≠ 33 := by unfold K; omega

theorem wK13 (t : Nat) : K t % 2048 ≠ 37 := by unfold K; omega

theorem wK14 (t : Nat) : K t % 2048 ≠ 39 := by unfold K; omega

theorem wK15 (t : Nat) : K t % 2048 ≠ 677 := by unfold K; omega

theorem wK16 (t : Nat) : K t % 2048 ≠ 29 := by unfold K; omega

theorem wK17 (t : Nat) : K t % 2048 ≠ 217 := by unfold K; omega

theorem wK18 (t : Nat) : K t % 2048 ≠ 1557 := by unfold K; omega

theorem wK19 (t : Nat) : K t % 2048 ≠ 43 := by unfold K; omega

theorem wK20 (t : Nat) : K t % 6144 ≠ 2097 := by unfold K; omega

theorem wK21 (t : Nat) : K t % 165888 ≠ 98353 := by unfold K; omega

theorem wK22 (t : Nat) : K t % 18432 ≠ 49 := by unfold K; omega

theorem wK23 (t : Nat) : K t % 18432 ≠ 12337 := by unfold K; omega

theorem wK24 (t : Nat) : K t % 165888 ≠ 6193 := by unfold K; omega

theorem wK25 (t : Nat) : K t % 165888 ≠ 24625 := by unfold K; omega

theorem wK26 (t : Nat) : K t % 165888 ≠ 43057 := by unfold K; omega

theorem wK27 (t : Nat) : K t % 165888 ≠ 61489 := by unfold K; omega

theorem wK28 (t : Nat) : K t % 165888 ≠ 79921 := by unfold K; omega

theorem wK29 (t : Nat) : K t % 165888 ≠ 116785 := by unfold K; omega

theorem wK30 (t : Nat) : K t % 165888 ≠ 135217 := by unfold K; omega

theorem wK31 (t : Nat) : K t % 165888 ≠ 153649 := by unfold K; omega

theorem wK32 (t : Nat) : K t % 6144 ≠ 55 := by unfold K; omega

theorem wK33 (t : Nat) : K t % 55296 ≠ 45111 := by unfold K; omega

theorem wK34 (t : Nat) : K t % 55296 ≠ 2103 := by unfold K; omega

theorem wK35 (t : Nat) : K t % 55296 ≠ 8247 := by unfold K; omega

theorem wK36 (t : Nat) : K t % 55296 ≠ 14391 := by unfold K; omega

theorem wK37 (t : Nat) : K t % 55296 ≠ 20535 := by unfold K; omega

theorem wK38 (t : Nat) : K t % 55296 ≠ 26679 := by unfold K; omega

theorem wK39 (t : Nat) : K t % 55296 ≠ 32823 := by unfold K; omega

theorem wK40 (t : Nat) : K t % 55296 ≠ 38967 := by unfold K; omega

theorem wK41 (t : Nat) : K t % 55296 ≠ 51255 := by unfold K; omega

theorem wK42 (t : Nat) : K t % 2048 ≠ 57 := by unfold K; omega

theorem wK43 (t : Nat) : K t % 2048 ≠ 69 := by unfold K; omega

theorem wK44 (t : Nat) : K t % 2048 ≠ 73 := by unfold K; omega

theorem weightK (t : Nat) : weightS sectors (K t) = 1 := by
  simp [weightS, sectors, wK0 t, wK1 t, wK2 t, wK3 t, wK4 t, wK5 t, wK6 t, wK7 t, wK8 t, wK9 t, wK10 t, wK11 t, wK12 t, wK13 t, wK14 t, wK15 t, wK16 t, wK17 t, wK18 t, wK19 t, wK20 t, wK21 t, wK22 t, wK23 t, wK24 t, wK25 t, wK26 t, wK27 t, wK28 t, wK29 t, wK30 t, wK31 t, wK32 t, wK33 t, wK34 t, wK35 t, wK36 t, wK37 t, wK38 t, wK39 t, wK40 t, wK41 t, wK42 t, wK43 t, wK44 t]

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

theorem safeK0 (t : Nat) : K t % 32 ≠ 3 := by unfold K; omega

theorem safeK1 (t : Nat) : K t % 256 ≠ 199 := by unfold K; omega

theorem safeK2 (t : Nat) : K t % 2048 ≠ 7 := by unfold K; omega

theorem safeK3 (t : Nat) : K t % 2048 ≠ 13 := by unfold K; omega

theorem safeK4 (t : Nat) : K t % 2048 ≠ 21 := by unfold K; omega

theorem safeK5 (t : Nat) : K t % 2048 ≠ 25 := by unfold K; omega

theorem safeK6 (t : Nat) : K t % 2048 ≠ 1 := by unfold K; omega

theorem safeK7 (t : Nat) : K t % 2048 ≠ 27 := by unfold K; omega

theorem safeK8 (t : Nat) : K t % 2048 ≠ 31 := by unfold K; omega

theorem safeK9 (t : Nat) : K t % 2048 ≠ 33 := by unfold K; omega

theorem safeK10 (t : Nat) : K t % 2048 ≠ 37 := by unfold K; omega

theorem safeK11 (t : Nat) : K t % 2048 ≠ 39 := by unfold K; omega

theorem safeK12 (t : Nat) : K t % 2048 ≠ 677 := by unfold K; omega

theorem safeK13 (t : Nat) : K t % 2048 ≠ 29 := by unfold K; omega

theorem safeK14 (t : Nat) : K t % 2048 ≠ 217 := by unfold K; omega

theorem safeK15 (t : Nat) : K t % 2048 ≠ 1557 := by unfold K; omega

theorem safeK16 (t : Nat) : K t % 2048 ≠ 43 := by unfold K; omega

theorem safeK17 (t : Nat) : K t % 2048 ≠ 49 := by unfold K; omega

theorem safeK18 (t : Nat) : K t % 2048 ≠ 55 := by unfold K; omega

theorem safeK19 (t : Nat) : K t % 2048 ≠ 57 := by unfold K; omega

theorem safeK20 (t : Nat) : K t % 2048 ≠ 69 := by unfold K; omega

theorem safeK21 (t : Nat) : K t % 2048 ≠ 1137 := by unfold K; omega

theorem safeK22 (t : Nat) : K t % 2048 ≠ 51 := by unfold K; omega

theorem safeK23 (t : Nat) : K t % 2048 ≠ 1569 := by unfold K; omega

theorem safeK24 (t : Nat) : K t % 2048 ≠ 2041 := by unfold K; omega

theorem safeK25 (t : Nat) : K t % 2048 ≠ 555 := by unfold K; omega

theorem safeK26 (t : Nat) : K t % 2048 ≠ 1239 := by unfold K; omega

theorem safeK27 (t : Nat) : K t % 2048 ≠ 405 := by unfold K; omega

theorem safeK28 (t : Nat) : K t % 2048 ≠ 829 := by unfold K; omega

theorem safeK29 (t : Nat) : K t % 2048 ≠ 73 := by unfold K; omega

theorem safeK30 (t : Nat) : K t % 2048 ≠ 341 := by unfold K; omega

theorem safeK31 (t : Nat) : K t % 2048 ≠ 1075 := by unfold K; omega

theorem safeK32 (t : Nat) : K t % 2 ≠ 0 := by unfold K; omega

theorem safeK33 (t : Nat) : K t % 3 ≠ 2 := by unfold K; omega

theorem safeK34 (t : Nat) : K t % 8192 ≠ 8191 := by unfold K; omega

theorem safeK35 (t : Nat) : K t % 32 ≠ 15 := by unfold K; omega

theorem safeK36 (t : Nat) : K t % 2048 ≠ 1585 := by unfold K; omega

theorem safeK37 (t : Nat) : K t % 196608 ≠ 45 := by unfold K; omega

theorem safeK38 (t : Nat) : K t % 128 ≠ 103 := by unfold K; omega

theorem safeK39 (t : Nat) : K t % 54 ≠ 9 := by unfold K; omega

theorem safeK40 (t : Nat) : K t % 256 ≠ 205 := by unfold K; omega

theorem safeK41 (t : Nat) : K t % 512 ≠ 343 := by unfold K; omega

theorem safeK42 (t : Nat) : K t % 2048 ≠ 443 := by unfold K; omega

theorem safeK43 (t : Nat) : K t % 2048 ≠ 797 := by unfold K; omega

theorem safeK44 (t : Nat) : K t % 2048 ≠ 1387 := by unfold K; omega

theorem safeK45 (t : Nat) : K t % 2048 ≠ 1431 := by unfold K; omega

theorem safeK46 (t : Nat) : K t % 2048 ≠ 1563 := by unfold K; omega

theorem safeK47 (t : Nat) : K t % 2048 ≠ 1917 := by unfold K; omega

theorem safeK48 (t : Nat) : K t % 2048 ≠ 683 := by unfold K; omega

theorem safeK49 (t : Nat) : K t % 2048 ≠ 1365 := by unfold K; omega

theorem safeK50 (t : Nat) : K t % 1179648 ≠ 771 := by unfold K; omega

theorem safeK51 (t : Nat) : K t % 2048 ≠ 85 := by unfold K; omega

theorem safeK52 (t : Nat) : K t % 2048 ≠ 1107 := by unfold K; omega

theorem safeK53 (t : Nat) : K t % 132385253716506547464430530075860649840888177660547345416192 ≠ 21148618350218792143851444410721880484263869801721642818673 := by unfold K; omega


theorem portable (t : Nat) (hj : P (J t)) (hk : P (K t)) : C (48*DP t+2-6) → C (48*DP t+2) := by
  intro h
  have ha : C (18*DP t-1) := meet (show iter 3 (48*DP t+2-6)=iter 0 (18*DP t-1) by rw [left t]; simp [iter,DP] <;> omega) h
  have hyj := hj (meet (show iter 4 (18*DP t-1)=iter 27 (X (J t)) by rw [pa t,pjx t]) ha)
  have hyk := hk (meet (show iter 19 (Y (J t))=iter 14 (X (K t)) by rw [pjy t,pkx t]) hyj)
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

theorem budgetK (t org : Nat) (h : 15000*DP t ≤ org) : 4096*rank (K t)<729*rank org := by
  have h1 := weight_pos sectors org
  have h2 : 2*org+1 ≤ weightS sectors org*(2*org+1) := by
    simpa using Nat.mul_le_mul_right (2*org+1) h1
  unfold rank
  rw [weightK]
  unfold K DP at *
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
#print axioms budgetK
end NexoGapSixPortable
