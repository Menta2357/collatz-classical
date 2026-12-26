import Lean
namespace NexoGapSixSmall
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


def DP (t : Nat) := (278384 + 4251528*t)
def J (t : Nat) := (711859213 + 10871635968*t)
def K (t : Nat) := (7415199 + 113246208*t)
theorem left_0 (t : Nat) : F (13362428 + 204073344*t) = (6681214 + 102036672*t) := by
  unfold F
  rw [if_pos (by omega : (13362428 + 204073344*t) % 2 = 0)]
  omega
theorem left_1 (t : Nat) : F (6681214 + 102036672*t) = (3340607 + 51018336*t) := by
  unfold F
  rw [if_pos (by omega : (6681214 + 102036672*t) % 2 = 0)]
  omega
theorem left_2 (t : Nat) : F (3340607 + 51018336*t) = (5010911 + 76527504*t) := by
  unfold F
  rw [if_neg (by omega : (3340607 + 51018336*t) % 2 ≠ 0)]
  omega
theorem left (t : Nat) : iter 3 (48*DP t+2-6) = (5010911 + 76527504*t) := by
  have h : (48*DP t+2-6) = (13362428 + 204073344*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
  rw [h]
  rw [iter,left_0 t]
  rw [iter,left_1 t]
  rw [iter,left_2 t]
  rfl
theorem right_0 (t : Nat) : F (13362434 + 204073344*t) = (6681217 + 102036672*t) := by
  unfold F
  rw [if_pos (by omega : (13362434 + 204073344*t) % 2 = 0)]
  omega
theorem right_1 (t : Nat) : F (6681217 + 102036672*t) = (10021826 + 153055008*t) := by
  unfold F
  rw [if_neg (by omega : (6681217 + 102036672*t) % 2 ≠ 0)]
  omega
theorem right_2 (t : Nat) : F (10021826 + 153055008*t) = (5010913 + 76527504*t) := by
  unfold F
  rw [if_pos (by omega : (10021826 + 153055008*t) % 2 = 0)]
  omega
theorem right (t : Nat) : iter 3 (48*DP t+2) = (5010913 + 76527504*t) := by
  have h : (48*DP t+2) = (13362434 + 204073344*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
  rw [h]
  rw [iter,right_0 t]
  rw [iter,right_1 t]
  rw [iter,right_2 t]
  rfl
theorem pa_0 (t : Nat) : F (5010911 + 76527504*t) = (7516367 + 114791256*t) := by
  unfold F
  rw [if_neg (by omega : (5010911 + 76527504*t) % 2 ≠ 0)]
  omega
theorem pa_1 (t : Nat) : F (7516367 + 114791256*t) = (11274551 + 172186884*t) := by
  unfold F
  rw [if_neg (by omega : (7516367 + 114791256*t) % 2 ≠ 0)]
  omega
theorem pa_2 (t : Nat) : F (11274551 + 172186884*t) = (16911827 + 258280326*t) := by
  unfold F
  rw [if_neg (by omega : (11274551 + 172186884*t) % 2 ≠ 0)]
  omega
theorem pa_3 (t : Nat) : F (16911827 + 258280326*t) = (25367741 + 387420489*t) := by
  unfold F
  rw [if_neg (by omega : (16911827 + 258280326*t) % 2 ≠ 0)]
  omega
theorem pa (t : Nat) : iter 4 (18*DP t-1) = (25367741 + 387420489*t) := by
  have h : (18*DP t-1) = (5010911 + 76527504*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
  rw [h]
  rw [iter,pa_0 t]
  rw [iter,pa_1 t]
  rw [iter,pa_2 t]
  rw [iter,pa_3 t]
  rfl
theorem pjx_0 (t : Nat) : F (2135577641 + 32614907904*t) = (3203366462 + 48922361856*t) := by
  unfold F
  rw [if_neg (by omega : (2135577641 + 32614907904*t) % 2 ≠ 0)]
  omega
theorem pjx_1 (t : Nat) : F (3203366462 + 48922361856*t) = (1601683231 + 24461180928*t) := by
  unfold F
  rw [if_pos (by omega : (3203366462 + 48922361856*t) % 2 = 0)]
  omega
theorem pjx_2 (t : Nat) : F (1601683231 + 24461180928*t) = (2402524847 + 36691771392*t) := by
  unfold F
  rw [if_neg (by omega : (1601683231 + 24461180928*t) % 2 ≠ 0)]
  omega
theorem pjx_3 (t : Nat) : F (2402524847 + 36691771392*t) = (3603787271 + 55037657088*t) := by
  unfold F
  rw [if_neg (by omega : (2402524847 + 36691771392*t) % 2 ≠ 0)]
  omega
theorem pjx_4 (t : Nat) : F (3603787271 + 55037657088*t) = (5405680907 + 82556485632*t) := by
  unfold F
  rw [if_neg (by omega : (3603787271 + 55037657088*t) % 2 ≠ 0)]
  omega
theorem pjx_5 (t : Nat) : F (5405680907 + 82556485632*t) = (8108521361 + 123834728448*t) := by
  unfold F
  rw [if_neg (by omega : (5405680907 + 82556485632*t) % 2 ≠ 0)]
  omega
theorem pjx_6 (t : Nat) : F (8108521361 + 123834728448*t) = (12162782042 + 185752092672*t) := by
  unfold F
  rw [if_neg (by omega : (8108521361 + 123834728448*t) % 2 ≠ 0)]
  omega
theorem pjx_7 (t : Nat) : F (12162782042 + 185752092672*t) = (6081391021 + 92876046336*t) := by
  unfold F
  rw [if_pos (by omega : (12162782042 + 185752092672*t) % 2 = 0)]
  omega
theorem pjx_8 (t : Nat) : F (6081391021 + 92876046336*t) = (9122086532 + 139314069504*t) := by
  unfold F
  rw [if_neg (by omega : (6081391021 + 92876046336*t) % 2 ≠ 0)]
  omega
theorem pjx_9 (t : Nat) : F (9122086532 + 139314069504*t) = (4561043266 + 69657034752*t) := by
  unfold F
  rw [if_pos (by omega : (9122086532 + 139314069504*t) % 2 = 0)]
  omega
theorem pjx_10 (t : Nat) : F (4561043266 + 69657034752*t) = (2280521633 + 34828517376*t) := by
  unfold F
  rw [if_pos (by omega : (4561043266 + 69657034752*t) % 2 = 0)]
  omega
theorem pjx_11 (t : Nat) : F (2280521633 + 34828517376*t) = (3420782450 + 52242776064*t) := by
  unfold F
  rw [if_neg (by omega : (2280521633 + 34828517376*t) % 2 ≠ 0)]
  omega
theorem pjx_12 (t : Nat) : F (3420782450 + 52242776064*t) = (1710391225 + 26121388032*t) := by
  unfold F
  rw [if_pos (by omega : (3420782450 + 52242776064*t) % 2 = 0)]
  omega
theorem pjx_13 (t : Nat) : F (1710391225 + 26121388032*t) = (2565586838 + 39182082048*t) := by
  unfold F
  rw [if_neg (by omega : (1710391225 + 26121388032*t) % 2 ≠ 0)]
  omega
theorem pjx_14 (t : Nat) : F (2565586838 + 39182082048*t) = (1282793419 + 19591041024*t) := by
  unfold F
  rw [if_pos (by omega : (2565586838 + 39182082048*t) % 2 = 0)]
  omega
theorem pjx_15 (t : Nat) : F (1282793419 + 19591041024*t) = (1924190129 + 29386561536*t) := by
  unfold F
  rw [if_neg (by omega : (1282793419 + 19591041024*t) % 2 ≠ 0)]
  omega
theorem pjx_16 (t : Nat) : F (1924190129 + 29386561536*t) = (2886285194 + 44079842304*t) := by
  unfold F
  rw [if_neg (by omega : (1924190129 + 29386561536*t) % 2 ≠ 0)]
  omega
theorem pjx_17 (t : Nat) : F (2886285194 + 44079842304*t) = (1443142597 + 22039921152*t) := by
  unfold F
  rw [if_pos (by omega : (2886285194 + 44079842304*t) % 2 = 0)]
  omega
theorem pjx_18 (t : Nat) : F (1443142597 + 22039921152*t) = (2164713896 + 33059881728*t) := by
  unfold F
  rw [if_neg (by omega : (1443142597 + 22039921152*t) % 2 ≠ 0)]
  omega
theorem pjx_19 (t : Nat) : F (2164713896 + 33059881728*t) = (1082356948 + 16529940864*t) := by
  unfold F
  rw [if_pos (by omega : (2164713896 + 33059881728*t) % 2 = 0)]
  omega
theorem pjx_20 (t : Nat) : F (1082356948 + 16529940864*t) = (541178474 + 8264970432*t) := by
  unfold F
  rw [if_pos (by omega : (1082356948 + 16529940864*t) % 2 = 0)]
  omega
theorem pjx_21 (t : Nat) : F (541178474 + 8264970432*t) = (270589237 + 4132485216*t) := by
  unfold F
  rw [if_pos (by omega : (541178474 + 8264970432*t) % 2 = 0)]
  omega
theorem pjx_22 (t : Nat) : F (270589237 + 4132485216*t) = (405883856 + 6198727824*t) := by
  unfold F
  rw [if_neg (by omega : (270589237 + 4132485216*t) % 2 ≠ 0)]
  omega
theorem pjx_23 (t : Nat) : F (405883856 + 6198727824*t) = (202941928 + 3099363912*t) := by
  unfold F
  rw [if_pos (by omega : (405883856 + 6198727824*t) % 2 = 0)]
  omega
theorem pjx_24 (t : Nat) : F (202941928 + 3099363912*t) = (101470964 + 1549681956*t) := by
  unfold F
  rw [if_pos (by omega : (202941928 + 3099363912*t) % 2 = 0)]
  omega
theorem pjx_25 (t : Nat) : F (101470964 + 1549681956*t) = (50735482 + 774840978*t) := by
  unfold F
  rw [if_pos (by omega : (101470964 + 1549681956*t) % 2 = 0)]
  omega
theorem pjx_26 (t : Nat) : F (50735482 + 774840978*t) = (25367741 + 387420489*t) := by
  unfold F
  rw [if_pos (by omega : (50735482 + 774840978*t) % 2 = 0)]
  omega
theorem pjx (t : Nat) : iter 27 (X (J t)) = (25367741 + 387420489*t) := by
  have h : (X (J t)) = (2135577641 + 32614907904*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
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
theorem pjy_0 (t : Nat) : F (19220198771 + 293534171136*t) = (28830298157 + 440301256704*t) := by
  unfold F
  rw [if_neg (by omega : (19220198771 + 293534171136*t) % 2 ≠ 0)]
  omega
theorem pjy_1 (t : Nat) : F (28830298157 + 440301256704*t) = (43245447236 + 660451885056*t) := by
  unfold F
  rw [if_neg (by omega : (28830298157 + 440301256704*t) % 2 ≠ 0)]
  omega
theorem pjy_2 (t : Nat) : F (43245447236 + 660451885056*t) = (21622723618 + 330225942528*t) := by
  unfold F
  rw [if_pos (by omega : (43245447236 + 660451885056*t) % 2 = 0)]
  omega
theorem pjy_3 (t : Nat) : F (21622723618 + 330225942528*t) = (10811361809 + 165112971264*t) := by
  unfold F
  rw [if_pos (by omega : (21622723618 + 330225942528*t) % 2 = 0)]
  omega
theorem pjy_4 (t : Nat) : F (10811361809 + 165112971264*t) = (16217042714 + 247669456896*t) := by
  unfold F
  rw [if_neg (by omega : (10811361809 + 165112971264*t) % 2 ≠ 0)]
  omega
theorem pjy_5 (t : Nat) : F (16217042714 + 247669456896*t) = (8108521357 + 123834728448*t) := by
  unfold F
  rw [if_pos (by omega : (16217042714 + 247669456896*t) % 2 = 0)]
  omega
theorem pjy_6 (t : Nat) : F (8108521357 + 123834728448*t) = (12162782036 + 185752092672*t) := by
  unfold F
  rw [if_neg (by omega : (8108521357 + 123834728448*t) % 2 ≠ 0)]
  omega
theorem pjy_7 (t : Nat) : F (12162782036 + 185752092672*t) = (6081391018 + 92876046336*t) := by
  unfold F
  rw [if_pos (by omega : (12162782036 + 185752092672*t) % 2 = 0)]
  omega
theorem pjy_8 (t : Nat) : F (6081391018 + 92876046336*t) = (3040695509 + 46438023168*t) := by
  unfold F
  rw [if_pos (by omega : (6081391018 + 92876046336*t) % 2 = 0)]
  omega
theorem pjy_9 (t : Nat) : F (3040695509 + 46438023168*t) = (4561043264 + 69657034752*t) := by
  unfold F
  rw [if_neg (by omega : (3040695509 + 46438023168*t) % 2 ≠ 0)]
  omega
theorem pjy_10 (t : Nat) : F (4561043264 + 69657034752*t) = (2280521632 + 34828517376*t) := by
  unfold F
  rw [if_pos (by omega : (4561043264 + 69657034752*t) % 2 = 0)]
  omega
theorem pjy_11 (t : Nat) : F (2280521632 + 34828517376*t) = (1140260816 + 17414258688*t) := by
  unfold F
  rw [if_pos (by omega : (2280521632 + 34828517376*t) % 2 = 0)]
  omega
theorem pjy_12 (t : Nat) : F (1140260816 + 17414258688*t) = (570130408 + 8707129344*t) := by
  unfold F
  rw [if_pos (by omega : (1140260816 + 17414258688*t) % 2 = 0)]
  omega
theorem pjy_13 (t : Nat) : F (570130408 + 8707129344*t) = (285065204 + 4353564672*t) := by
  unfold F
  rw [if_pos (by omega : (570130408 + 8707129344*t) % 2 = 0)]
  omega
theorem pjy_14 (t : Nat) : F (285065204 + 4353564672*t) = (142532602 + 2176782336*t) := by
  unfold F
  rw [if_pos (by omega : (285065204 + 4353564672*t) % 2 = 0)]
  omega
theorem pjy_15 (t : Nat) : F (142532602 + 2176782336*t) = (71266301 + 1088391168*t) := by
  unfold F
  rw [if_pos (by omega : (142532602 + 2176782336*t) % 2 = 0)]
  omega
theorem pjy_16 (t : Nat) : F (71266301 + 1088391168*t) = (106899452 + 1632586752*t) := by
  unfold F
  rw [if_neg (by omega : (71266301 + 1088391168*t) % 2 ≠ 0)]
  omega
theorem pjy_17 (t : Nat) : F (106899452 + 1632586752*t) = (53449726 + 816293376*t) := by
  unfold F
  rw [if_pos (by omega : (106899452 + 1632586752*t) % 2 = 0)]
  omega
theorem pjy_18 (t : Nat) : F (53449726 + 816293376*t) = (26724863 + 408146688*t) := by
  unfold F
  rw [if_pos (by omega : (53449726 + 816293376*t) % 2 = 0)]
  omega
theorem pjy (t : Nat) : iter 19 (Y (J t)) = (26724863 + 408146688*t) := by
  have h : (Y (J t)) = (19220198771 + 293534171136*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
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
theorem pkx_0 (t : Nat) : F (22245599 + 339738624*t) = (33368399 + 509607936*t) := by
  unfold F
  rw [if_neg (by omega : (22245599 + 339738624*t) % 2 ≠ 0)]
  omega
theorem pkx_1 (t : Nat) : F (33368399 + 509607936*t) = (50052599 + 764411904*t) := by
  unfold F
  rw [if_neg (by omega : (33368399 + 509607936*t) % 2 ≠ 0)]
  omega
theorem pkx_2 (t : Nat) : F (50052599 + 764411904*t) = (75078899 + 1146617856*t) := by
  unfold F
  rw [if_neg (by omega : (50052599 + 764411904*t) % 2 ≠ 0)]
  omega
theorem pkx_3 (t : Nat) : F (75078899 + 1146617856*t) = (112618349 + 1719926784*t) := by
  unfold F
  rw [if_neg (by omega : (75078899 + 1146617856*t) % 2 ≠ 0)]
  omega
theorem pkx_4 (t : Nat) : F (112618349 + 1719926784*t) = (168927524 + 2579890176*t) := by
  unfold F
  rw [if_neg (by omega : (112618349 + 1719926784*t) % 2 ≠ 0)]
  omega
theorem pkx_5 (t : Nat) : F (168927524 + 2579890176*t) = (84463762 + 1289945088*t) := by
  unfold F
  rw [if_pos (by omega : (168927524 + 2579890176*t) % 2 = 0)]
  omega
theorem pkx_6 (t : Nat) : F (84463762 + 1289945088*t) = (42231881 + 644972544*t) := by
  unfold F
  rw [if_pos (by omega : (84463762 + 1289945088*t) % 2 = 0)]
  omega
theorem pkx_7 (t : Nat) : F (42231881 + 644972544*t) = (63347822 + 967458816*t) := by
  unfold F
  rw [if_neg (by omega : (42231881 + 644972544*t) % 2 ≠ 0)]
  omega
theorem pkx_8 (t : Nat) : F (63347822 + 967458816*t) = (31673911 + 483729408*t) := by
  unfold F
  rw [if_pos (by omega : (63347822 + 967458816*t) % 2 = 0)]
  omega
theorem pkx_9 (t : Nat) : F (31673911 + 483729408*t) = (47510867 + 725594112*t) := by
  unfold F
  rw [if_neg (by omega : (31673911 + 483729408*t) % 2 ≠ 0)]
  omega
theorem pkx_10 (t : Nat) : F (47510867 + 725594112*t) = (71266301 + 1088391168*t) := by
  unfold F
  rw [if_neg (by omega : (47510867 + 725594112*t) % 2 ≠ 0)]
  omega
theorem pkx_11 (t : Nat) : F (71266301 + 1088391168*t) = (106899452 + 1632586752*t) := by
  unfold F
  rw [if_neg (by omega : (71266301 + 1088391168*t) % 2 ≠ 0)]
  omega
theorem pkx_12 (t : Nat) : F (106899452 + 1632586752*t) = (53449726 + 816293376*t) := by
  unfold F
  rw [if_pos (by omega : (106899452 + 1632586752*t) % 2 = 0)]
  omega
theorem pkx_13 (t : Nat) : F (53449726 + 816293376*t) = (26724863 + 408146688*t) := by
  unfold F
  rw [if_pos (by omega : (53449726 + 816293376*t) % 2 = 0)]
  omega
theorem pkx (t : Nat) : iter 14 (X (K t)) = (26724863 + 408146688*t) := by
  have h : (X (K t)) = (22245599 + 339738624*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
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
theorem pky_0 (t : Nat) : F (200210393 + 3057647616*t) = (300315590 + 4586471424*t) := by
  unfold F
  rw [if_neg (by omega : (200210393 + 3057647616*t) % 2 ≠ 0)]
  omega
theorem pky_1 (t : Nat) : F (300315590 + 4586471424*t) = (150157795 + 2293235712*t) := by
  unfold F
  rw [if_pos (by omega : (300315590 + 4586471424*t) % 2 = 0)]
  omega
theorem pky_2 (t : Nat) : F (150157795 + 2293235712*t) = (225236693 + 3439853568*t) := by
  unfold F
  rw [if_neg (by omega : (150157795 + 2293235712*t) % 2 ≠ 0)]
  omega
theorem pky_3 (t : Nat) : F (225236693 + 3439853568*t) = (337855040 + 5159780352*t) := by
  unfold F
  rw [if_neg (by omega : (225236693 + 3439853568*t) % 2 ≠ 0)]
  omega
theorem pky_4 (t : Nat) : F (337855040 + 5159780352*t) = (168927520 + 2579890176*t) := by
  unfold F
  rw [if_pos (by omega : (337855040 + 5159780352*t) % 2 = 0)]
  omega
theorem pky_5 (t : Nat) : F (168927520 + 2579890176*t) = (84463760 + 1289945088*t) := by
  unfold F
  rw [if_pos (by omega : (168927520 + 2579890176*t) % 2 = 0)]
  omega
theorem pky_6 (t : Nat) : F (84463760 + 1289945088*t) = (42231880 + 644972544*t) := by
  unfold F
  rw [if_pos (by omega : (84463760 + 1289945088*t) % 2 = 0)]
  omega
theorem pky_7 (t : Nat) : F (42231880 + 644972544*t) = (21115940 + 322486272*t) := by
  unfold F
  rw [if_pos (by omega : (42231880 + 644972544*t) % 2 = 0)]
  omega
theorem pky_8 (t : Nat) : F (21115940 + 322486272*t) = (10557970 + 161243136*t) := by
  unfold F
  rw [if_pos (by omega : (21115940 + 322486272*t) % 2 = 0)]
  omega
theorem pky_9 (t : Nat) : F (10557970 + 161243136*t) = (5278985 + 80621568*t) := by
  unfold F
  rw [if_pos (by omega : (10557970 + 161243136*t) % 2 = 0)]
  omega
theorem pky_10 (t : Nat) : F (5278985 + 80621568*t) = (7918478 + 120932352*t) := by
  unfold F
  rw [if_neg (by omega : (5278985 + 80621568*t) % 2 ≠ 0)]
  omega
theorem pky_11 (t : Nat) : F (7918478 + 120932352*t) = (3959239 + 60466176*t) := by
  unfold F
  rw [if_pos (by omega : (7918478 + 120932352*t) % 2 = 0)]
  omega
theorem pky_12 (t : Nat) : F (3959239 + 60466176*t) = (5938859 + 90699264*t) := by
  unfold F
  rw [if_neg (by omega : (3959239 + 60466176*t) % 2 ≠ 0)]
  omega
theorem pky_13 (t : Nat) : F (5938859 + 90699264*t) = (8908289 + 136048896*t) := by
  unfold F
  rw [if_neg (by omega : (5938859 + 90699264*t) % 2 ≠ 0)]
  omega
theorem pky_14 (t : Nat) : F (8908289 + 136048896*t) = (13362434 + 204073344*t) := by
  unfold F
  rw [if_neg (by omega : (8908289 + 136048896*t) % 2 ≠ 0)]
  omega
theorem pky_15 (t : Nat) : F (13362434 + 204073344*t) = (6681217 + 102036672*t) := by
  unfold F
  rw [if_pos (by omega : (13362434 + 204073344*t) % 2 = 0)]
  omega
theorem pky_16 (t : Nat) : F (6681217 + 102036672*t) = (10021826 + 153055008*t) := by
  unfold F
  rw [if_neg (by omega : (6681217 + 102036672*t) % 2 ≠ 0)]
  omega
theorem pky_17 (t : Nat) : F (10021826 + 153055008*t) = (5010913 + 76527504*t) := by
  unfold F
  rw [if_pos (by omega : (10021826 + 153055008*t) % 2 = 0)]
  omega
theorem pky (t : Nat) : iter 18 (Y (K t)) = (5010913 + 76527504*t) := by
  have h : (Y (K t)) = (200210393 + 3057647616*t) := by first | rfl | (try simp only [DP,J,K,X,Y]; omega)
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
end NexoGapSixSmall
