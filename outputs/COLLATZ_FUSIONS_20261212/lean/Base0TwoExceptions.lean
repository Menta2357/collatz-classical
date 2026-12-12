import Base0Orders10To12
namespace Base0TwoExceptions
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosRank VecinosResiduals Base0Variable620 Base0Early620 Base0Regional574 Base0Orders10To12

def highG (k e : Nat) := 3^(9+k)*e
def reserve (e : Nat) := 8192*e-1
def H (e : Nat) := 531441*e

theorem highCuts (k e : Nat) (pos : 0<e) :
    orbit (X (index k e)) (14+k)=81*highG k e-1 ∧
    orbit (X (secondAux k e)) (3+k)=highG k e-1 := by
  let z := 3*(3^k*e)
  have zp : 0<z := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) pos)
  obtain ⟨l,_,_,r,_,_⟩ := firstAuxBooks z zp
  change orbit (X (firstAux k e)) 15+1=531441*z at l
  change orbit (Y (firstAux k e)) 15+1=6561*z at r
  obtain ⟨a,b,_⟩ := physicalMeetings k e pos
  have g : highG k e=19683*(3^k*e) := by unfold highG; rw [Nat.pow_add,Nat.mul_assoc]
  dsimp [z] at l r
  rw [g]; omega

theorem high1 (j : Nat) : Path (1*(2431+16384*j)-1) 14 ((6561*(2431+16384*j)+8225)/16384) 8 14786 "EOOOOOOEOEEOEE" := by
  have p : Path 2430 14 974 8 14786 "EOOOOOOEOEEOEE" := by unfold Path; decide +kernel
  rw [show 1*(2431+16384*j)-1=2430+2^14*(1*j) by omega,
      show (6561*(2431+16384*j)+8225)/16384=974+3^8*(1*j) by omega]
  exact liftPath p _

theorem high81 (j : Nat) : Path (81*(2431+16384*j)-1) 14 ((6561*(2431+16384*j)+8225)/16384) 4 8306 "EOOOEEEEEEEEEO" := by
  have p : Path 196910 14 974 4 8306 "EOOOEEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show 81*(2431+16384*j)-1=196910+2^14*(81*j) by omega,
      show (6561*(2431+16384*j)+8225)/16384=974+3^4*(81*j) by omega]
  exact liftPath p _

theorem cutX (j : Nat) : Path (X (reserve (319+512*j))) 13 (9*H (319+512*j)-1) 13 1586131 "OOOOOOOOOOOOO" := by
  have p : Path 7839743 13 1525767110 13 1586131 "OOOOOOOOOOOOO" := by unfold Path; decide +kernel
  rw [show X (reserve (319+512*j))=7839743+2^13*(1536*j) by unfold X reserve; omega,
      show 9*H (319+512*j)-1=1525767110+3^13*(1536*j) by unfold H; omega]
  exact liftPath p _

theorem bookX (j : Nat) : Path (X (reserve (319+512*j))) 22 ((81*H (319+512*j)+1)/512) 15 14357099 "OOOOOOOOOOOOOEOOEEEEEE" := by
  have p : Path 7839743 22 26820125 15 14357099 "OOOOOOOOOOOOOEOOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (reserve (319+512*j))=7839743+2^22*(3*j) by unfold X reserve; omega,
      show (81*H (319+512*j)+1)/512=26820125+3^15*(3*j) by unfold H; omega]
  exact liftPath p _

theorem cutY (j : Nat) : Path (Y (reserve (319+512*j))) 13 (H (319+512*j)-10) 9 55861 "OEOOEOOEOOEOO" := by
  have p : Path 70557689 13 169529669 9 55861 "OEOOEOOEOOEOO" := by unfold Path; decide +kernel
  rw [show Y (reserve (319+512*j))=70557689+2^13*(13824*j) by unfold Y reserve; omega,
      show H (319+512*j)-10=169529669+3^9*(13824*j) by unfold H; omega]
  exact liftPath p _

theorem bookY (j : Nat) : Path (Y (reserve (319+512*j))) 22 ((81*H (319+512*j)+1)/512) 13 11168453 "OEOOEOOEOOEOOOEEEOEEOO" := by
  have p : Path 70557689 22 26820125 13 11168453 "OEOOEOOEOOEOOOEEEOEEOO" := by unfold Path; decide +kernel
  rw [show Y (reserve (319+512*j))=70557689+2^22*(27*j) by unfold Y reserve; omega,
      show (81*H (319+512*j)+1)/512=26820125+3^13*(27*j) by unfold H; omega]
  exact liftPath p _

theorem highMeeting (k e : Nat) (pos : 0<e) (guard : highG k e%16384=2431) :
    orbit (X (index k e)) (k+28)=(6561*highG k e+8225)/16384 ∧
    orbit (X (secondAux k e)) (k+17)=(6561*highG k e+8225)/16384 := by
  let j := highG k e/16384
  have g : highG k e=2431+16384*j := by dsimp [j]; omega
  obtain ⟨a,b⟩ := highCuts k e pos
  constructor
  · rw [show k+28=(14+k)+14 by omega,orbit_add,a,g]; exact (high81 j).1
  · rw [show k+17=(3+k)+14 by omega,orbit_add,b,g]; simpa only [Nat.one_mul] using (high1 j).1

theorem highTransfer (k e : Nat) (pos : 0<e) (guard : highG k e%16384=2431)
    (ps : Transfer (secondAux k e)) : Transfer (index k e) := by
  obtain ⟨a,b⟩ := highMeeting k e pos guard
  intro hx
  have c := (converges_shift _ (k+28)).mpr hx
  rw [a,← b] at c
  have cy := ps ((converges_shift _ (k+17)).mp c)
  apply (converges_shift _ 11).mp
  rwa [(originalYBook k e pos).1]

theorem reservePhase (e : Nat) : H e%512=335 ↔ e%512=319 := by
  have test : ∀ i : Fin 512, (497*i.val)%512=335 ↔ i.val=319 := by decide +kernel
  have r := test ⟨e%512,Nat.mod_lt _ (by decide)⟩
  unfold H; rw [Nat.mul_mod]; exact r

theorem reserveTransfer (e : Nat) (guard : e%512=319) : Transfer (reserve e) := by
  let j := e/512
  have eq : e=319+512*j := by dsimp [j]; omega
  rw [eq]; intro hx
  have c := (converges_shift _ 22).mpr hx
  rw [(bookX j).1,← (bookY j).1] at c
  exact (converges_shift _ 22).mp c

theorem price (t h d k e : Nat) (lo : 10≤h) (hi : h≤12) (entry : B t+1=2^h*d)
    (od : d%2=1) (pos : 0<e) (eq : pivotIndex h d=index k e) : secondAux k e<w t := by
  have small : G h d<w t := by
    have cases : h=10 ∨ h=11 ∨ h=12 := by omega
    rcases cases with rfl|rfl|rfl <;> unfold G w B at * <;> simp only [Nat.reduceSub,Nat.reducePow] at * <;> omega
  have sc := scale h d od
  have sig : sigma (G h d)=1 ∨ sigma (G h d)=3 := by unfold sigma; split <;> simp
  have xv := (labels t h d lo hi entry od).2.1
  rw [eq] at xv
  unfold X VecinosRank.index at xv
  have p := Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n:=k)) pos
  unfold secondAux
  rcases sig with f|f <;> rw [f] at sc <;> omega

theorem edge (t h d : Nat) (phase : t%1024=620) (lo : 10≤h) (hi : h≤12)
    (entry : B t+1=2^h*d) (od : d%2=1) (ih : LocalIH t)
    (exception : (∃ k e, k≤10 ∧ e%2=1 ∧ pivotIndex h d=index k e ∧ highG k e%16384=2431) ∨
                 (∃ e, pivotIndex h d+1=8192*e ∧ e%512=319)) : Transfer (w t) := by
  obtain ⟨_,xv,yv,_,_⟩ := labels t h d lo hi entry od
  have pv : Transfer (pivotIndex h d) := by
    rcases exception with ⟨k,e,cap,odd,eq,guard⟩|⟨e,eq,guard⟩
    · have pos : 0<e := by omega
      obtain ⟨_,b,_,ob,_,eb⟩ := auxiliaryRanks k e odd
      have ps := ih _ (price t h d k e lo hi entry od pos eq) ⟨3+k,b,by omega,ob,eb⟩ (auxiliariesEligible0 k e pos).2
      rw [eq]; exact highTransfer k e pos guard ps
    · rw [show pivotIndex h d=reserve e by unfold reserve; omega]; exact reserveTransfer e guard
  obtain ⟨la,ra,ea⟩ := aBase t h d phase lo hi entry od
  obtain ⟨l,r⟩ := cut t h d lo entry od
  rw [← xv] at l
  rw [← yv] at r
  intro hx
  have c := (converges_shift _ (h+15)).mpr hx
  rw [l] at c
  have cy := pv c
  rw [← r] at cy
  have ya := ih _ la ra ea ((converges_shift _ (h+2)).mp cy)
  apply (converges_shift _ 13).mp
  rw [(py _).1]; exact ya

end Base0TwoExceptions
