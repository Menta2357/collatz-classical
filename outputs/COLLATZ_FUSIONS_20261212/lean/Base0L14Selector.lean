import Base0L14Phases
namespace Base0L14Selector
open Base0L14Phases Base0Orders10To12 Base0Regional574 Base0Early620 Base0Variable620 CollatzCharacterBridge.CoberturaInverted

private theorem pivotBook (n : Nat) (odd : (3*n)%2=1) :
    sigma (3*n)*(3*n)+3 = 12*((J (3*n)-2)/3+1) := by
  unfold sigma J
  split <;> rename_i phase <;> omega

private theorem undo (m a i c offset k b x : Nat)
    (inv : i*a=1+m*k) (aligned : i*c+offset=m*b) :
    (i*(a*x+c)+offset)%m=x%m := by
  rw [Nat.mul_add,← Nat.mul_assoc,inv,Nat.add_mul,Nat.one_mul,Nat.add_assoc,
      Nat.add_assoc,aligned,Nat.mul_assoc,← Nat.mul_add,Nat.add_mul_mod_self_left]

private theorem select (m a i c E x e k b offset : Nat)
    (inv : i*a=1+m*k) (aligned : i*c+offset=m*b) (modulus : E*32768=m)
    (eq : a*x+c=E*(531441*e)) (hl : (531441*e)%32768=16385) :
    x%m=(i*(E*16385)+offset)%m := by
  have hz : 531441*e=16385+32768*(531441*e/32768) := by
    rw [← hl]; exact (Nat.mod_add_div _ _).symm
  rw [← undo m a i c offset k b x inv aligned,eq,hz,Nat.mul_add,← Nat.mul_assoc,modulus,
      Nat.mul_add,Nat.add_right_comm (i*(E*16385)),Nat.mul_left_comm i m,
      Nat.add_mul_mod_self_left]

theorem select10_1 {x d e : Nat} (g : Guard x 10 1 d e) : x%1099511627776=212179859052 := by
  obtain ⟨_,hb,od,sg,pv,_,hl⟩ := g
  have hb' : 1884+2187*x=2^10*d := by unfold B at hb; rw [Nat.add_right_comm] at hb; exact hb
  have phys := pivotBook (2187*d) (by rw [← Nat.mul_assoc,Nat.mul_mod,od])
  change sigma (6561*d)=1 at sg
  change (J (6561*d)-2)/3+1=8192*e at pv
  rw [← Nat.mul_assoc 3 2187 d] at phys
  change sigma (6561*d)*(6561*d)+3=12*((J (6561*d)-2)/3+1) at phys
  rw [sg,pv] at phys
  have eq : 2541865828329*x+2190244799412=33554432*(531441*e) := by
    calc
      _ = 1162261467*(1884+2187*x)+544195584 := by simp only [Nat.mul_add,← Nat.mul_assoc]; rw [Nat.add_right_comm,Nat.add_comm]; done
      _ = 1162261467*(2^10*d)+544195584 := by rw [hb']
      _ = 181398528*(1*(6561*d)+3) := by simp only [Nat.mul_add,← Nat.mul_assoc]
      _ = _ := by rw [phys]; simp only [← Nat.mul_assoc]
  exact select 1099511627776 2541865828329 89085462617 2190244799412 33554432 x e 205948975442 177459670522 140474037868
    (by decide) (by decide) (by decide) eq hl

theorem select11_1 {x d e : Nat} (g : Guard x 11 1 d e) : x%2199023255552=1712040493676 := by
  obtain ⟨_,hb,od,sg,pv,_,hl⟩ := g
  have hb' : 1884+2187*x=2^11*d := by unfold B at hb; rw [Nat.add_right_comm] at hb; exact hb
  have phys := pivotBook (6561*d) (by rw [← Nat.mul_assoc,Nat.mul_mod,od])
  change sigma (19683*d)=1 at sg
  change (J (19683*d)-2)/3+1=8192*e at pv
  rw [← Nat.mul_assoc 3 6561 d] at phys
  change sigma (19683*d)*(19683*d)+3=12*((J (19683*d)-2)/3+1) at phys
  rw [sg,pv] at phys
  have eq : 7625597484987*x+6570190202652=67108864*(531441*e) := by
    calc
      _ = 3486784401*(1884+2187*x)+1088391168 := by simp only [Nat.mul_add,← Nat.mul_assoc]; rw [Nat.add_right_comm,Nat.add_comm]; done
      _ = 3486784401*(2^11*d)+1088391168 := by rw [hb']
      _ = 362797056*(1*(19683*d)+3) := by simp only [Nat.mul_add,← Nat.mul_assoc]
      _ = _ := by rw [phys]; simp only [← Nat.mul_assoc]
  exact select 2199023255552 7625597484987 1495710657907 6570190202652 67108864 x e 5186706144379 4468849288325 931228861036
    (by decide) (by decide) (by decide) eq hl

theorem select11_3 {x d e : Nat} (g : Guard x 11 3 d e) : x%2199023255552=779823665772 := by
  obtain ⟨_,hb,od,sg,pv,_,hl⟩ := g
  have hb' : 1884+2187*x=2^11*d := by unfold B at hb; rw [Nat.add_right_comm] at hb; exact hb
  have phys := pivotBook (6561*d) (by rw [← Nat.mul_assoc,Nat.mul_mod,od])
  change sigma (19683*d)=3 at sg
  change (J (19683*d)-2)/3+1=8192*e at pv
  rw [← Nat.mul_assoc 3 6561 d] at phys
  change sigma (19683*d)*(19683*d)+3=12*((J (19683*d)-2)/3+1) at phys
  rw [sg,pv] at phys
  have eq : 22876792454961*x+19708393825620=67108864*(531441*e) := by
    calc
      _ = 10460353203*(1884+2187*x)+1088391168 := by simp only [Nat.mul_add,← Nat.mul_assoc]; rw [Nat.add_right_comm,Nat.add_comm]; done
      _ = 10460353203*(2^11*d)+1088391168 := by rw [hb']
      _ = 362797056*(3*(19683*d)+3) := by simp only [Nat.mul_add,← Nat.mul_assoc]
      _ = _ := by rw [phys]; simp only [← Nat.mul_assoc]
  exact select 2199023255552 22876792454961 1231577971153 19708393825620 67108864 x e 12812303629366 11037820369185 1985568625260
    (by decide) (by decide) (by decide) eq hl

theorem select12_1 {x d e : Nat} (g : Guard x 12 1 d e) : x%4398046511104=1245932079724 := by
  obtain ⟨_,hb,od,sg,pv,_,hl⟩ := g
  have hb' : 1884+2187*x=2^12*d := by unfold B at hb; rw [Nat.add_right_comm] at hb; exact hb
  have phys := pivotBook (19683*d) (by rw [← Nat.mul_assoc,Nat.mul_mod,od])
  change sigma (59049*d)=1 at sg
  change (J (59049*d)-2)/3+1=8192*e at pv
  rw [← Nat.mul_assoc 3 19683 d] at phys
  change sigma (59049*d)*(59049*d)+3=12*((J (59049*d)-2)/3+1) at phys
  rw [sg,pv] at phys
  have eq : 22876792454961*x+19709482216788=134217728*(531441*e) := by
    calc
      _ = 10460353203*(1884+2187*x)+2176782336 := by simp only [Nat.mul_add,← Nat.mul_assoc]; rw [Nat.add_right_comm,Nat.add_comm]; done
      _ = 10460353203*(2^12*d)+2176782336 := by rw [hb']
      _ = 725594112*(1*(59049*d)+3) := by simp only [Nat.mul_add,← Nat.mul_assoc]
      _ = _ := by rw [phys]; simp only [← Nat.mul_assoc]
  exact select 4398046511104 22876792454961 1231577971153 19709482216788 134217728 x e 6406151814683 5519214965041 3657421998700
    (by decide) (by decide) (by decide) eq hl

theorem select12_3 {x d e : Nat} (g : Guard x 12 3 d e) : x%4398046511104=2090469698156 := by
  obtain ⟨_,hb,od,sg,pv,_,hl⟩ := g
  have hb' : 1884+2187*x=2^12*d := by unfold B at hb; rw [Nat.add_right_comm] at hb; exact hb
  have phys := pivotBook (19683*d) (by rw [← Nat.mul_assoc,Nat.mul_mod,od])
  change sigma (59049*d)=3 at sg
  change (J (59049*d)-2)/3+1=8192*e at pv
  rw [← Nat.mul_assoc 3 19683 d] at phys
  change sigma (59049*d)*(59049*d)+3=12*((J (59049*d)-2)/3+1) at phys
  rw [sg,pv] at phys
  have eq : 68630377364883*x+59124093085692=134217728*(531441*e) := by
    calc
      _ = 31381059609*(1884+2187*x)+2176782336 := by simp only [Nat.mul_add,← Nat.mul_assoc]; rw [Nat.add_right_comm,Nat.add_comm]; done
      _ = 31381059609*(2^12*d)+2176782336 := by rw [hb']
      _ = 725594112*(3*(59049*d)+3) := by simp only [Nat.mul_add,← Nat.mul_assoc]
      _ = _ := by rw [phys]; simp only [← Nat.mul_assoc]
  exact select 4398046511104 68630377364883 3342556997787 59124093085692 134217728 x e 52159736724605 44934870648238 2894299671148
    (by decide) (by decide) (by decide) eq hl

inductive Phase where
  | h10s1
  | h11s1
  | h11s3
  | h12s1
  | h12s3
  | h10s3
  deriving DecidableEq, Repr
def height : Phase → Nat
  | .h10s1 => 10
  | .h11s1 => 11
  | .h11s3 => 11
  | .h12s1 => 12
  | .h12s3 => 12
  | .h10s3 => 10
def sign : Phase → Nat
  | .h10s1 => 1
  | .h11s1 => 1
  | .h11s3 => 3
  | .h12s1 => 1
  | .h12s3 => 3
  | .h10s3 => 3
def representative : Phase → Nat
  | .h10s1 => 212179859052
  | .h11s1 => 1712040493676
  | .h11s3 => 779823665772
  | .h12s1 => 1245932079724
  | .h12s3 => 2090469698156
  | .h10s3 => 1012877872748
def modulus (φ : Phase) := 2^(height φ+30)
theorem activation (φ : Phase) (j : Nat) :
    ∃ d e, Guard (representative φ+modulus φ*j) (height φ) (sign φ) d e := by
  cases φ
  · exact ⟨_,_,Phase10_1.producer j⟩
  · exact ⟨_,_,Phase11_1.producer j⟩
  · exact ⟨_,_,Phase11_3.producer j⟩
  · exact ⟨_,_,Phase12_1.producer j⟩
  · exact ⟨_,_,Phase12_3.producer j⟩
  · exact ⟨_,_,Base0WholeL14.producer j⟩
theorem exhaustive (φ : Phase) {x d e : Nat} (g : Guard x (height φ) (sign φ) d e) :
    x%modulus φ=representative φ := by
  cases φ
  · exact select10_1 g
  · exact select11_1 g
  · exact select11_3 g
  · exact select12_1 g
  · exact select12_3 g
  · obtain ⟨_,hb,od,sg,pv,_,hl⟩ := g
    obtain ⟨j,rfl⟩ := Base0WholeL14.exhaustive _ _ _ hb od sg pv hl
    unfold Base0WholeL14.t
    exact Nat.add_mul_mod_self_left _ _ _
theorem coverage (φ : Phase) (x : Nat) :
    (∃ d e, Guard x (height φ) (sign φ) d e) ↔ x%modulus φ=representative φ := by
  constructor
  · rintro ⟨d,e,g⟩; exact exhaustive φ g
  · intro hm
    have g := activation φ (x/modulus φ)
    rw [← hm,Nat.mod_add_div] at g
    exact g
theorem transferPhase (φ : Phase) {x d e : Nat} (g : Guard x (height φ) (sign φ) d e)
    (ih : LocalIH x) : Transfer (w x) := by
  have hm := exhaustive φ g
  have hx : x=representative φ+modulus φ*(x/modulus φ) := by rw [← hm,Nat.mod_add_div]
  generalize x/modulus φ = j at hx
  subst x
  cases φ
  · exact Phase10_1.transfer j ih
  · exact Phase11_1.transfer j ih
  · exact Phase11_3.transfer j ih
  · exact Phase12_1.transfer j ih
  · exact Phase12_3.transfer j ih
  · obtain ⟨_,hb,od,sg,pv,_,hl⟩ := g
    exact Base0WholeL14.transferProducer _ _ _ hb od sg pv hl ih

theorem selector {x h p d e : Nat} (hr : h=10 ∨ h=11 ∨ h=12) (pr : p=1 ∨ p=3)
    (g : Guard x h p d e) : ∃ φ, height φ=h ∧ sign φ=p ∧
      x%modulus φ=representative φ ∧ (LocalIH x → Transfer (w x)) := by
  rcases hr with rfl | rfl | rfl <;> rcases pr with rfl | rfl
  · exact ⟨.h10s1,rfl,rfl,exhaustive .h10s1 g,transferPhase .h10s1 g⟩
  · exact ⟨.h10s3,rfl,rfl,exhaustive .h10s3 g,transferPhase .h10s3 g⟩
  · exact ⟨.h11s1,rfl,rfl,exhaustive .h11s1 g,transferPhase .h11s1 g⟩
  · exact ⟨.h11s3,rfl,rfl,exhaustive .h11s3 g,transferPhase .h11s3 g⟩
  · exact ⟨.h12s1,rfl,rfl,exhaustive .h12s1 g,transferPhase .h12s1 g⟩
  · exact ⟨.h12s3,rfl,rfl,exhaustive .h12s3 g,transferPhase .h12s3 g⟩

theorem uniquePhase (φ ψ : Phase) (h : height φ=height ψ) (s : sign φ=sign ψ) : φ=ψ := by
  cases φ <;> cases ψ <;> simp_all [height,sign]
theorem disjoint {φ ψ : Phase} {x : Nat} (a : x%modulus φ=representative φ)
    (b : x%modulus ψ=representative ψ) : φ=ψ := by
  have dv (θ : Phase) : 2^40 ∣ modulus θ := by cases θ <;> decide
  have same : representative φ % 2^40 = representative ψ % 2^40 := by
    rw [← a,← b,Nat.mod_mod_of_dvd _ (dv φ),Nat.mod_mod_of_dvd _ (dv ψ)]
  cases φ <;> cases ψ <;> first | rfl | (revert same; decide)
end Base0L14Selector
