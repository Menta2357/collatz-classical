import Base0WholeGuard
namespace Base0Orders10To12
open CollatzCharacterBridge.CoberturaInverted Base0Regional574 Base0Variable620 Base0Early620 VecinosRank VecinosResiduals

def sigma (g : Nat) := if g%4=1 then 1 else 3
def pivotIndex (h d : Nat) := (J (G h d)-2)/3
def LocalIH (t : Nat) := ∀ i, i<w t → LowRank i → Eligible0 i → Transfer i
def High (h d : Nat) := ∃ k e, e%2=1 ∧ pivotIndex h d=VecinosRank.index k e ∧
  h+k≤(if sigma (G h d)=3 then 13 else 15)
def Admitted (h d : Nat) := Fusion701Pruned.NeighborGuard (pivotIndex h d) ∨
  (LowRank (pivotIndex h d) ∧ ¬8192 ∣ (pivotIndex h d+1)) ∨ High h d

private theorem orders {h : Nat} (lo : 10≤h) (hi : h≤12) : h=10 ∨ h=11 ∨ h=12 := by omega
theorem scale (h d : Nat) (od : d%2=1) : 4*J (G h d)+1=sigma (G h d)*G h d := by
  have odd : G h d%2=1 := by simp [G,Nat.mul_mod,Nat.pow_mod 3,od]
  unfold J sigma; split <;> omega

theorem labels (t h d : Nat) (lo : 10≤h) (hi : h≤12) (entry : B t+1=2^h*d) (od : d%2=1) :
    J (G h d)%9=2 ∧ X (pivotIndex h d)=J (G h d) ∧ Y (pivotIndex h d)=9*J (G h d)+2 ∧
    pivotIndex h d<w t ∧ ¬3 ∣ (pivotIndex h d+1) := by
  have sc := scale h d od
  have sig : sigma (G h d)=1 ∨ sigma (G h d)=3 := by unfold sigma; split <;> simp
  have factor : ∃ m, G h d=9*m := by
    refine ⟨3^(h-4)*d,?_⟩
    unfold G; rw [show h-2=(h-4)+2 by omega,Nat.pow_add]
    change 3^(h-4)*9*d=_; ac_rfl
  obtain ⟨m,hm⟩ := factor
  have em : ∃ z, 4*J (G h d)+1=9*z := by
    refine ⟨sigma (G h d)*m,?_⟩
    calc
      _ = sigma (G h d)*G h d := sc
      _ = sigma (G h d)*(9*m) := congrArg (sigma (G h d)*·) hm
      _ = _ := by ac_rfl
  obtain ⟨z,ez⟩ := em
  have eq : J (G h d)%9=2 := by omega
  have bound : 4*J (G h d)+1≤3*G h d := by rw [sc]; rcases sig with f|f <;> rw [f] <;> omega
  have price : J (G h d)<3*w t := by
    clear sc hm ez eq
    generalize J (G h d)=pivot at bound ⊢
    unfold w B G at *
    rcases orders lo hi with rfl|rfl|rfl <;> simp only [Nat.reduceSub,Nat.reducePow] at bound entry <;> omega
  unfold X Y pivotIndex
  generalize J (G h d)=pivot at eq price ⊢
  omega

theorem aBase (t h d : Nat) (phase : t%1024=620) (lo : 10≤h) (hi : h≤12)
    (entry : B t+1=2^h*d) (od : d%2=1) : a t<w t ∧ LowRank (a t) ∧ Eligible0 (a t) := by
  have mod : a t%4=3 := by unfold a; omega
  refine ⟨by unfold a w; omega,⟨0,a t+2,by decide,by omega,by simp⟩,?_,?_,?_⟩
  · rintro ⟨m,e⟩; unfold a at e; omega
  · rintro ⟨m,e⟩
    have eq : 3*(a t+1)=2^h*d := by rw [← entry]; unfold a B; omega
    rcases orders lo hi with rfl|rfl|rfl <;> simp only [Nat.reducePow] at eq <;> omega
  · rintro (⟨a,k,c,e,_,_⟩ | ⟨a,k,c,e,_,_⟩) <;> omega

set_option maxHeartbeats 4000000 in
private theorem capped {h k d t e : Nat} (lo : 10≤h) (hi : h≤12)
    (entry : B t+1=2^h*d) (od : d%2=1) (pos : 0<e)
    (eq : pivotIndex h d=VecinosRank.index k e)
    (bound : h+k≤(if sigma (G h d)=3 then 13 else 15)) :
    secondAux k e<firstAux k e ∧ firstAux k e<w t := by
  have sc := scale h d od
  have xv := (labels t h d lo hi entry od).2.1
  rw [eq] at xv
  unfold X VecinosRank.index at xv
  have sig : sigma (G h d)=1 ∨ sigma (G h d)=3 := by unfold sigma; split <;> simp
  have ks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by split at bound <;> omega
  have np := Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n:=k)) pos
  have np' := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=k)) pos
  have rel : 196608*(2^k*e)=sigma (G h d)*G h d+15 := by omega
  let S := sigma (G h d)
  have prod : (2^(h+k+1))*(98304*(3^k*e)) =
      3^k*(S*3^(h-2)*(1884+2187*t)+15*2^h) := by
    have en : 1884+2187*t=2^h*d := by unfold B at entry; omega
    rw [en,Nat.pow_add,Nat.pow_add]
    calc
      _ = 3^k*(2^h*(196608*(2^k*e))) := by
        rw [show 196608=2*98304 by decide]; simp only [Nat.pow_one]; ac_rfl
      _ = 3^k*(2^h*(S*G h d+15)) := by rw [rel]
      _ = _ := by unfold G; rw [Nat.mul_add]; ac_rfl
  have price : 3^k*(S*3^(h-2)*(1884+2187*t)+15*2^h)<2^(h+k+1)*(w t+6) := by
    change h+k≤(if S=3 then 13 else 15) at bound
    change S=1 ∨ S=3 at sig
    clear prod eq rel sc xv entry np np' pos od
    unfold w
    rcases sig with sig|sig <;> rw [sig] at bound ⊢ <;> simp at bound <;>
      rcases orders lo hi with rfl|rfl|rfl <;> rcases ks with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | contradiction | (simp only [Nat.reduceSub,Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at *; omega)
  rw [← prod] at price
  have small := Nat.lt_of_mul_lt_mul_left price
  have pk : 2^k≤3^k := Nat.pow_le_pow_left (by decide) k
  have pe := Nat.mul_le_mul_right e pk
  unfold secondAux firstAux
  omega

private theorem neighbor {v : Nat} (g : Fusion701Pruned.NeighborGuard v) : Transfer v := by
  rcases g with ⟨a,k,c,rfl,e,f⟩ | ⟨a,k,c,rfl,e,f⟩
  · exact (Base0Neighbors.base0_even_transfer Fusion701Cobertura.stable a k c e f).mp
  · exact (Base0Neighbors.base0_odd_transfer Fusion701Cobertura.stable a k c e f).mp

theorem edge (t h d : Nat) (phase : t%1024=620) (lo : 10≤h) (hi : h≤12)
    (entry : B t+1=2^h*d) (od : d%2=1) (adm : Admitted h d) (ih : LocalIH t) : Transfer (w t) := by
  obtain ⟨_,xv,yv,lt,three⟩ := labels t h d lo hi entry od
  have pv : Transfer (pivotIndex h d) := by
    rcases adm with ng|⟨rank,bnd⟩|⟨k,e,odd,eq,cap⟩
    · exact neighbor ng
    · by_cases ng : Fusion701Pruned.NeighborGuard (pivotIndex h d)
      · exact neighbor ng
      · exact ih _ lt rank ⟨three,bnd,ng⟩
    · have pos : 0<e := by omega
      obtain ⟨l,r⟩ := capped lo hi entry od pos eq cap
      obtain ⟨a,b,oa,ob,ea,eb⟩ := auxiliaryRanks k e odd
      obtain ⟨p,q⟩ := auxiliariesEligible0 k e pos
      rw [eq]
      apply transferOfAuxiliaries k e pos
      · exact ih _ r ⟨2,a,by decide,oa,ea⟩ p
      · have small : 3+k<14 := by split at cap <;> omega
        exact ih _ (Nat.lt_trans l r) ⟨3+k,b,small,ob,eb⟩ q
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

def Covered (i : Nat) := ∃ t h d, i=w t ∧ t%1024=620 ∧ 10≤h ∧ h≤12 ∧ B t+1=2^h*d ∧ d%2=1 ∧ Admitted h d
def Remaining0 := ∀ i, LowRank i → Eligible0 i → ¬Covered i → Transfer i
theorem restore (rem : Remaining0) : LowResidual0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro r e
    by_cases g : Covered i
    · obtain ⟨t,h,d,rfl,phase,lo,hi,entry,od,adm⟩ := g
      exact edge t h d phase lo hi entry od adm ih
    · exact rem i r e g
end Base0Orders10To12
