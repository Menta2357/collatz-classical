import Base65K2
import VecinosResiduals
import K2CostWindow

namespace K2R25Clocks
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals TerrasClock
open Base0Length32 (Book)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def s (z : Nat) := 8+2^23*z
def t (z : Nat) := 7437170461+2^34*s z
def a (z : Nat) := Base65K2.originalIndex (t z)
def q (z : Nat) := 19602470139+2^24*3^19*z
def h (z : Nat) := 565922359+562949953421312*z
def b (z : Nat) := 131665394+1162261467*h z
def w (z : Nat) := 7109931200+62762119218*h z
def c (z : Nat) := 3461478781910777610+7996018508417728512*s z
def d (z : Nat) := 4*3^14*q z-2
def e (z : Nat) := (3^12*q z-3)/4
def A (z : Nat) := 3^25*q z-1
def Bstar (z : Nat) := 7594398566859277946+7554510350456935214481408*z
def L (z : Nat) := 701481248482113043244+4*3^55*z
def R (z : Nat) := 146662302950765+4*3^41*z

theorem origin (z : Nat) :
    a z = 83058775304823747704+82622523984287312658825216*z := by
  have v := Base65K2.inputValue (t z)
  change 27*a z+20=10094780+15479341056*t z at v
  unfold t s at v
  omega

theorem reserve (z : Nat) :
    t z = 29+256*h z ∧ b z+1=2^25*q z ∧ q z%2=1 ∧
    A z+1=3^25*q z ∧ 4*X (e z)+1=3^13*q z := by
  unfold t b A X e q h s
  omega

theorem original_domain (z : Nat) : LowRank (a z) ∧ Eligible65 (a z) := by
  rw [show a z=308+324*(256354244767974529+255007790074960841539584*z) by
        rw [origin]; omega]
  exact rankOne65Eligible _

private theorem aux {i : Nat} (two : (i+2)%8=4) (three : (i+1)%3≠0) :
    LowRank i ∧ Eligible0 i := by
  refine ⟨⟨2,(i+2)/4,by decide,by omega,by omega⟩,?_,?_,?_⟩
  · rintro ⟨m,hm⟩
    omega
  · rintro ⟨m,hm⟩
    omega
  · rintro (⟨u,k,c,hi,_,_⟩ | ⟨u,k,c,hi,_,_⟩) <;> omega

theorem source_domain (z : Nat) :
    e z<d z ∧ d z<c z ∧ c z<a z ∧
    (LowRank (e z) ∧ Eligible0 (e z)) ∧ (LowRank (d z) ∧ Eligible0 (d z)) ∧
    (LowRank (c z) ∧ Eligible0 (c z)) := by
  rw [origin]
  unfold e d c q s
  refine ⟨by omega, by omega, by omega, aux ?_ ?_, aux ?_ ?_, aux ?_ ?_⟩ <;> omega

private theorem appendBook {x y u n o b k i f : Nat}
    (p : Book x y n o b) (r : Book y u k i f) :
    Book x u (n+k) (o+i) (3^i*b+2^n*f) := by
  unfold Book
  rw [orbit_add, oddCount_add, additive_add, p.1, p.2.1, p.2.2, r.1, r.2.1, r.2.2]
  exact ⟨rfl,rfl,rfl⟩

-- EEOOOOEOEOOOEOOEEOEOEOOEO
theorem history25 (z : Nat) : Book (Y (a z)) (Y (w z)) 25 15 157852012 := by
  have base : Book 2242586933230241188028 958999137411592614494 25 15 157852012 := by
    unfold Book
    exact ⟨by decide, by decide, by decide⟩
  rw [show (Y (a z))=2242586933230241188028+2^25*(66483263599150104576*z) by rw [origin]; unfold Y; omega,
      show (Y (w z))=958999137411592614494+3^15*(66483263599150104576*z) by unfold Y w h; omega]
  exact Base65K2.liftBook base _

-- EOOOOEO
theorem history7 (z : Nat) : Book (Y (w z)) (Y (c z)) 7 5 454 := by
  have base : Book 958999137411592614494 1820599924929820354082 7 5 454 := by
    unfold Book
    exact ⟨by decide, by decide, by decide⟩
  rw [show (Y (w z))=958999137411592614494+2^7*(7452829425317891637510144*z) by unfold Y w h; omega,
      show (Y (c z))=1820599924929820354082+3^5*(7452829425317891637510144*z) by unfold Y c s; omega]
  exact Base65K2.liftBook base _

theorem history (z : Nat) : Book (Y (a z)) (Y (c z)) 32 20 53591751044 := by
  have composed := appendBook (history25 z) (history7 z)
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at composed
  exact composed

-- EOEEEEOEOEOOOEOEEEOEEOEOEO
theorem prefix26 (z : Nat) : Book (X (a z)) (b z) 26 11 93784850 := by
  have base : Book 249176325914471243114 657749751311106047 26 11 93784850 := by
    unfold Book
    exact ⟨by decide, by decide, by decide⟩
  rw [show (X (a z))=249176325914471243114+2^26*(3693514644397228032*z) by rw [origin]; unfold X; omega,
      show (b z)=657749751311106047+3^11*(3693514644397228032*z) by unfold b h; omega]
  exact Base65K2.liftBook base _

-- OOOOOOOOOOOOOOOOOOOOOOOOO
theorem run25 (z : Nat) : Book (b z) (A z) 25 25 847255055011 := by
  have base : Book 657749751311106047 16608949665721240922576 25 25 847255055011 := by
    unfold Book
    exact ⟨by decide, by decide, by decide⟩
  rw [show (b z)=657749751311106047+2^25*(19499511680335872*z) by unfold b h; omega,
      show (A z)=16608949665721240922576+3^25*(19499511680335872*z) by unfold A q; omega]
  exact Base65K2.liftBook base _

theorem toA (z : Nat) : Book (X (a z)) (A z) 51 36 136321159403366056054 := by
  have composed := appendBook (prefix26 z) (run25 z)
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at composed
  exact composed

-- EEEEOEEOOEOOEOOOOEEEOO
theorem left (z : Nat) : Book (A z) (L z) 22 11 18911504 := by
  have base : Book 16608949665721240922576 701481248482113043244 22 11 18911504 := by
    unfold Book
    exact ⟨by decide, by decide, by decide⟩
  rw [show (A z)=16608949665721240922576+2^22*(3939083608734444931524*z) by unfold A q; omega,
      show (L z)=701481248482113043244+3^11*(3939083608734444931524*z) by unfold L; omega]
  exact Base65K2.liftBook base _

-- EEEOOOOOEEEOEOEEOEEO
theorem right (z : Nat) : Book (X (e z)) (R z) 20 9 986648 := by
  have base : Book 7813167249855224 146662302950765 20 9 986648 := by
    unfold Book
    exact ⟨by decide, by decide, by decide⟩
  rw [show (X (e z))=7813167249855224+2^20*(7412080755407364*z) by unfold X e q; omega,
      show (R z)=146662302950765+3^9*(7412080755407364*z) by unfold R; omega]
  exact Base65K2.liftBook base _

-- EEEE
theorem back4 (z : Nat) : Book (X (d z)) (Y (e z)) 4 0 0 := by
  have base : Book 1125096083979152288 70318505248697018 4 0 0 := by
    unfold Book
    exact ⟨by decide, by decide, by decide⟩
  rw [show (X (d z))=1125096083979152288+2^4*(69949169911638289022976*z) by unfold X d q; omega,
      show (Y (e z))=70318505248697018+3^0*(69949169911638289022976*z) by unfold Y e q; omega]
  exact Base65K2.liftBook base _

-- EO
theorem back2 (z : Nat) : Book (Y (d z)) (Bstar z) 2 1 2 := by
  have base : Book 10125864755812370594 7594398566859277946 2 1 2 := by
    unfold Book
    exact ⟨by decide, by decide, by decide⟩
  rw [show (Y (d z))=10125864755812370594+2^2*(2518170116818978404827136*z) by unfold Y d q; omega,
      show (Bstar z)=7594398566859277946+3^1*(2518170116818978404827136*z) by unfold Bstar; omega]
  exact Base65K2.liftBook base _

-- EEEEEOEOOOOEOOOEEEO
theorem back19 (z : Nat) : Book (X (c z)) (Bstar z) 19 9 1379488 := by
  have base : Book 202288880547757817120 7594398566859277946 19 9 1379488 := by
    unfold Book
    exact ⟨by decide, by decide, by decide⟩
  rw [show (X (c z))=202288880547757817120+2^19*(383808888404050968576*z) by unfold X c s; omega,
      show (Bstar z)=7594398566859277946+3^9*(383808888404050968576*z) by unfold Bstar; omega]
  exact Base65K2.liftBook base _

theorem offset (z : Nat) :
    L z + 4478041 = 3^14 * R z ∧ L z%4=0 ∧ R z%4=1 := by
  unfold L R
  omega

/-- Neither a uniform meeting nor even a single exceptional seed at any
    of these 25 pairs of clocks. Includes all possible continuations. -/
theorem excluded_window (z n : Nat) (bound : n ≤ 24) :
    orbit (A z) (22+n) ≠ orbit (X (e z)) (20+n) := by
  rw [orbit_add, orbit_add (X (e z)), (left z).1, (right z).1]
  apply K2CostWindow.separate _ _ n 4194304 13
  · exact Nat.pow_le_pow_right (by decide) bound
  · unfold L R
    omega
  · have eq := (offset z).1
    omega

/-- A meeting at any earlier clock with the same offset survives to 46/44. -/
theorem excluded_through_46_44 (z k : Nat) (bound : k ≤ 44) :
    orbit (A z) (k+2) ≠ orbit (X (e z)) k := by
  intro hit
  have late := congrArg (fun x => orbit x (44-k)) hit
  change orbit (orbit (A z) (k+2)) (44-k) =
    orbit (orbit (X (e z)) k) (44-k) at late
  rw [← orbit_add, ← orbit_add, show k+2+(44-k)=46 by omega,
      show k+(44-k)=44 by omega] at late
  exact excluded_window z 24 (by decide) late

theorem no_meeting_36_34 (z : Nat) :
    orbit (A z) 36 ≠ orbit (X (e z)) 34 :=
  excluded_window z 14 (by decide)

/-- The costs include the physical 51 steps leading to A from X(a). -/
theorem original_window (z n : Nat) (bound : n ≤ 24) :
    orbit (X (a z)) (51+(22+n)) ≠ orbit (X (e z)) (20+n) := by
  rw [orbit_add (X (a z)) 51, (toA z).1]
  exact excluded_window z n bound

theorem full_books (z n : Nat) :
    Book (X (a z)) (orbit (L z) n) (73+n) (47+oddCount (L z) n)
      (3^(oddCount (L z) n)*(3^11*136321159403366056054+2^51*18911504)
        +2^73*additive (L z) n) ∧
    Book (X (e z)) (orbit (R z) n) (20+n) (9+oddCount (R z) n)
      (3^(oddCount (R z) n)*986648+2^20*additive (R z) n) := by
  have stay (x : Nat) : Book x (orbit x n) n (oddCount x n) (additive x n) :=
    ⟨rfl,rfl,rfl⟩
  have pref := appendBook (toA z) (left z)
  rw [show (51:Nat)+22=73 by decide, show (36:Nat)+11=47 by decide] at pref
  have lbook := appendBook pref (stay (L z))
  have rbook := appendBook (right z) (stay (R z))
  exact ⟨lbook,rbook⟩

private theorem share {x y n o f : Nat} (p : Book x y n o f) :
    Converges x ↔ Converges y := by
  have t := converges_shift x n
  rw [p.1] at t
  exact t.symm

/-- The outstanding input is an implication. It is not inferred from
    mere eligibility of the smaller indices. -/
theorem transfer_of_entry (z : Nat) (base : LowResidual0)
    (entry : Converges (A z) → Converges (X (e z))) :
    Transfer (a z) := by
  intro start
  obtain ⟨_,_,_,he,hd,hc⟩ := source_domain z
  have ye := base _ he.1 he.2 (entry ((share (toA z)).mp start))
  have yd := base _ hd.1 hd.2 ((share (back4 z)).mpr ye)
  have xc := (share (back19 z)).mpr ((share (back2 z)).mp yd)
  exact (share (history z)).mpr (base _ hc.1 hc.2 xc)

end K2R25Clocks
