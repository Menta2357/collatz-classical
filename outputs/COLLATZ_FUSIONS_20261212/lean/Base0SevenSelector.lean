import Base0SevenReserve
namespace Base0SevenSelector
open Base0SevenReserve Base0Orders10To12 Base0Regional574 Base0Early620 Base0Variable620 CollatzCharacterBridge.CoberturaInverted

private theorem pivotBook (n : Nat) (odd : (3*n)%2=1) :
    sigma (3*n)*(3*n)+3 = 12*((J (3*n)-2)/3+1) := by
  unfold sigma J
  split <;> rename_i phase <;> omega

private theorem undo (m a i c offset k b x : Nat)
    (inv : i*a=1+m*k) (aligned : i*c+offset=m*b) :
    (i*(a*x+c)+offset)%m=x%m := by
  rw [Nat.mul_add,← Nat.mul_assoc,inv,Nat.add_mul,Nat.one_mul,Nat.add_assoc,
      Nat.add_assoc,aligned,Nat.mul_assoc,← Nat.mul_add,Nat.add_mul_mod_self_left]

private theorem select (m a i c E x e k b offset q z : Nat)
    (inv : i*a=1+m*k) (aligned : i*c+offset=m*b) (modulus : E*q=m)
    (eq : a*x+c=E*(531441*e)) (hl : (531441*e)%q=z) :
    x%m=(i*(E*z)+offset)%m := by
  have hz : 531441*e=z+q*(531441*e/q) := by
    rw [← hl]; exact (Nat.mod_add_div _ _).symm
  rw [← undo m a i c offset k b x inv aligned,eq,hz,Nat.mul_add,← Nat.mul_assoc,modulus,
      Nat.mul_add,Nat.add_right_comm (i*(E*z)),Nat.mul_left_comm i m,
      Nat.add_mul_mod_self_left]

theorem select1 {x d e : Nat} (g : Guard x 10 1 d e 2 1) : x%67108864=48739948 := by
  obtain ⟨⟨_,hb,od,sg,pv,_⟩,hl⟩ := g
  have hb' : 1884+2187*x=2^10*d := by unfold B at hb; rw [Nat.add_right_comm] at hb; exact hb
  have phys := pivotBook (2187*d) (by rw [← Nat.mul_assoc,Nat.mul_mod,od])
  change sigma (6561*d)=1 at sg
  change (J (6561*d)-2)/3+1=8192*e at pv
  rw [← Nat.mul_assoc 3 2187 d] at phys
  change sigma (6561*d)*(6561*d)+3=12*((J (6561*d)-2)/3+1) at phys
  rw [sg,pv] at phys
  have eq : 2541865828329*x+2190244799412=33554432*(531441*e) := by
    calc
      _ = 1162261467*(1884+2187*x)+544195584 := by simp only [Nat.mul_add,← Nat.mul_assoc]; rw [Nat.add_right_comm,Nat.add_comm]
      _ = 1162261467*(2^10*d)+544195584 := by rw [hb']
      _ = 181398528*(1*(6561*d)+3) := by simp only [Nat.mul_add,← Nat.mul_assoc]
      _ = _ := by rw [phys]; simp only [← Nat.mul_assoc]
  exact select 67108864 2541865828329 32000089 2190244799412 33554432 x e 1212059449145 1044393010631 15185516 2 1
    (by decide) (by decide) (by decide) eq hl

theorem select2 {x d e : Nat} (g : Guard x 10 3 d e 2 1) : x%67108864=3788396 := by
  obtain ⟨⟨_,hb,od,sg,pv,_⟩,hl⟩ := g
  have hb' : 1884+2187*x=2^10*d := by unfold B at hb; rw [Nat.add_right_comm] at hb; exact hb
  have phys := pivotBook (2187*d) (by rw [← Nat.mul_assoc,Nat.mul_mod,od])
  change sigma (6561*d)=3 at sg
  change (J (6561*d)-2)/3+1=8192*e at pv
  rw [← Nat.mul_assoc 3 2187 d] at phys
  change sigma (6561*d)*(6561*d)+3=12*((J (6561*d)-2)/3+1) at phys
  rw [sg,pv] at phys
  have eq : 7625597484987*x+6569646007068=33554432*(531441*e) := by
    calc
      _ = 3486784401*(1884+2187*x)+544195584 := by simp only [Nat.mul_add,← Nat.mul_assoc]; rw [Nat.add_right_comm,Nat.add_comm]
      _ = 3486784401*(2^10*d)+544195584 := by rw [hb']
      _ = 181398528*(3*(6561*d)+3) := by simp only [Nat.mul_add,← Nat.mul_assoc]
      _ = _ := by rw [phys]; simp only [← Nat.mul_assoc]
  exact select 67108864 7625597484987 55405939 6569646007068 33554432 x e 6295791105803 5423984019745 37342828 2 1
    (by decide) (by decide) (by decide) eq hl

theorem select3 {x d e : Nat} (g : Guard x 11 3 d e 2 1) : x%134217728=18666092 := by
  obtain ⟨⟨_,hb,od,sg,pv,_⟩,hl⟩ := g
  have hb' : 1884+2187*x=2^11*d := by unfold B at hb; rw [Nat.add_right_comm] at hb; exact hb
  have phys := pivotBook (6561*d) (by rw [← Nat.mul_assoc,Nat.mul_mod,od])
  change sigma (19683*d)=3 at sg
  change (J (19683*d)-2)/3+1=8192*e at pv
  rw [← Nat.mul_assoc 3 6561 d] at phys
  change sigma (19683*d)*(19683*d)+3=12*((J (19683*d)-2)/3+1) at phys
  rw [sg,pv] at phys
  have eq : 22876792454961*x+19708393825620=67108864*(531441*e) := by
    calc
      _ = 10460353203*(1884+2187*x)+1088391168 := by simp only [Nat.mul_add,← Nat.mul_assoc]; rw [Nat.add_right_comm,Nat.add_comm]
      _ = 10460353203*(2^11*d)+1088391168 := by rw [hb']
      _ = 362797056*(3*(19683*d)+3) := by simp only [Nat.mul_add,← Nat.mul_assoc]
      _ = _ := by rw [phys]; simp only [← Nat.mul_assoc]
  exact select 134217728 22876792454961 130316753 19708393825620 67108864 x e 22211889265369 19135578648747 85774956 2 1
    (by decide) (by decide) (by decide) eq hl

theorem select4 {x d e : Nat} (g : Guard x 12 1 d e 2 1) : x%268435456=123128428 := by
  obtain ⟨⟨_,hb,od,sg,pv,_⟩,hl⟩ := g
  have hb' : 1884+2187*x=2^12*d := by unfold B at hb; rw [Nat.add_right_comm] at hb; exact hb
  have phys := pivotBook (19683*d) (by rw [← Nat.mul_assoc,Nat.mul_mod,od])
  change sigma (59049*d)=1 at sg
  change (J (59049*d)-2)/3+1=8192*e at pv
  rw [← Nat.mul_assoc 3 19683 d] at phys
  change sigma (59049*d)*(59049*d)+3=12*((J (59049*d)-2)/3+1) at phys
  rw [sg,pv] at phys
  have eq : 22876792454961*x+19709482216788=134217728*(531441*e) := by
    calc
      _ = 10460353203*(1884+2187*x)+2176782336 := by simp only [Nat.mul_add,← Nat.mul_assoc]; rw [Nat.add_right_comm,Nat.add_comm]
      _ = 10460353203*(2^12*d)+2176782336 := by rw [hb']
      _ = 725594112*(1*(59049*d)+3) := by simp only [Nat.mul_add,← Nat.mul_assoc]
      _ = _ := by rw [phys]; simp only [← Nat.mul_assoc]
  exact select 268435456 22876792454961 264534481 19709482216788 134217728 x e 22544340860165 19423058811564 257346156 2 1
    (by decide) (by decide) (by decide) eq hl

theorem select5 {x d e : Nat} (g : Guard x 11 1 d e 4 1) : x%268435456=227590764 := by
  obtain ⟨⟨_,hb,od,sg,pv,_⟩,hl⟩ := g
  have hb' : 1884+2187*x=2^11*d := by unfold B at hb; rw [Nat.add_right_comm] at hb; exact hb
  have phys := pivotBook (6561*d) (by rw [← Nat.mul_assoc,Nat.mul_mod,od])
  change sigma (19683*d)=1 at sg
  change (J (19683*d)-2)/3+1=8192*e at pv
  rw [← Nat.mul_assoc 3 6561 d] at phys
  change sigma (19683*d)*(19683*d)+3=12*((J (19683*d)-2)/3+1) at phys
  rw [sg,pv] at phys
  have eq : 7625597484987*x+6570190202652=67108864*(531441*e) := by
    calc
      _ = 3486784401*(1884+2187*x)+1088391168 := by simp only [Nat.mul_add,← Nat.mul_assoc]; rw [Nat.add_right_comm,Nat.add_comm]
      _ = 3486784401*(2^11*d)+1088391168 := by rw [hb']
      _ = 362797056*(1*(19683*d)+3) := by simp only [Nat.mul_add,← Nat.mul_assoc]
      _ = _ := by rw [phys]; simp only [← Nat.mul_assoc]
  exact select 268435456 7625597484987 256732531 6570190202652 67108864 x e 7293145890191 6283750980639 26264172 4 1
    (by decide) (by decide) (by decide) eq hl

theorem select6 {x d e : Nat} (g : Guard x 12 3 d e 4 1) : x%536870912=431237740 := by
  obtain ⟨⟨_,hb,od,sg,pv,_⟩,hl⟩ := g
  have hb' : 1884+2187*x=2^12*d := by unfold B at hb; rw [Nat.add_right_comm] at hb; exact hb
  have phys := pivotBook (19683*d) (by rw [← Nat.mul_assoc,Nat.mul_mod,od])
  change sigma (59049*d)=3 at sg
  change (J (59049*d)-2)/3+1=8192*e at pv
  rw [← Nat.mul_assoc 3 19683 d] at phys
  change sigma (59049*d)*(59049*d)+3=12*((J (59049*d)-2)/3+1) at phys
  rw [sg,pv] at phys
  have eq : 68630377364883*x+59124093085692=134217728*(531441*e) := by
    calc
      _ = 31381059609*(1884+2187*x)+2176782336 := by simp only [Nat.mul_add,← Nat.mul_assoc]; rw [Nat.add_right_comm,Nat.add_comm]
      _ = 31381059609*(2^12*d)+2176782336 := by rw [hb']
      _ = 725594112*(3*(59049*d)+3) := by simp only [Nat.mul_add,← Nat.mul_assoc]
      _ = _ := by rw [phys]; simp only [← Nat.mul_assoc]
  exact select 536870912 68630377364883 535570587 59124093085692 134217728 x e 68464151567485 58980891927605 28584556 4 1
    (by decide) (by decide) (by decide) eq hl

theorem select7 {x d e : Nat} (g : Guard x 11 1 d e 4 3) : x%268435456=93373036 := by
  obtain ⟨⟨_,hb,od,sg,pv,_⟩,hl⟩ := g
  have hb' : 1884+2187*x=2^11*d := by unfold B at hb; rw [Nat.add_right_comm] at hb; exact hb
  have phys := pivotBook (6561*d) (by rw [← Nat.mul_assoc,Nat.mul_mod,od])
  change sigma (19683*d)=1 at sg
  change (J (19683*d)-2)/3+1=8192*e at pv
  rw [← Nat.mul_assoc 3 6561 d] at phys
  change sigma (19683*d)*(19683*d)+3=12*((J (19683*d)-2)/3+1) at phys
  rw [sg,pv] at phys
  have eq : 7625597484987*x+6570190202652=67108864*(531441*e) := by
    calc
      _ = 3486784401*(1884+2187*x)+1088391168 := by simp only [Nat.mul_add,← Nat.mul_assoc]; rw [Nat.add_right_comm,Nat.add_comm]
      _ = 3486784401*(2^11*d)+1088391168 := by rw [hb']
      _ = 362797056*(1*(19683*d)+3) := by simp only [Nat.mul_add,← Nat.mul_assoc]
      _ = _ := by rw [phys]; simp only [← Nat.mul_assoc]
  exact select 268435456 7625597484987 256732531 6570190202652 67108864 x e 7293145890191 6283750980639 26264172 4 3
    (by decide) (by decide) (by decide) eq hl

theorem select8 {x d e : Nat} (g : Guard x 12 3 d e 4 3) : x%536870912=162802284 := by
  obtain ⟨⟨_,hb,od,sg,pv,_⟩,hl⟩ := g
  have hb' : 1884+2187*x=2^12*d := by unfold B at hb; rw [Nat.add_right_comm] at hb; exact hb
  have phys := pivotBook (19683*d) (by rw [← Nat.mul_assoc,Nat.mul_mod,od])
  change sigma (59049*d)=3 at sg
  change (J (59049*d)-2)/3+1=8192*e at pv
  rw [← Nat.mul_assoc 3 19683 d] at phys
  change sigma (59049*d)*(59049*d)+3=12*((J (59049*d)-2)/3+1) at phys
  rw [sg,pv] at phys
  have eq : 68630377364883*x+59124093085692=134217728*(531441*e) := by
    calc
      _ = 31381059609*(1884+2187*x)+2176782336 := by simp only [Nat.mul_add,← Nat.mul_assoc]; rw [Nat.add_right_comm,Nat.add_comm]
      _ = 31381059609*(2^12*d)+2176782336 := by rw [hb']
      _ = 725594112*(3*(59049*d)+3) := by simp only [Nat.mul_add,← Nat.mul_assoc]
      _ = _ := by rw [phys]; simp only [← Nat.mul_assoc]
  exact select 536870912 68630377364883 535570587 59124093085692 134217728 x e 68464151567485 58980891927605 28584556 4 3
    (by decide) (by decide) (by decide) eq hl

def Covered (x : Nat) := x%67108864=48739948 ∨ x%67108864=3788396 ∨ x%134217728=18666092 ∨ x%268435456=123128428 ∨ x%268435456=227590764 ∨ x%536870912=431237740 ∨ x%268435456=93373036
def Remainder (x : Nat) := x%536870912=162802284
theorem disjoint {x : Nat} (r : Remainder x) : ¬ Covered x := by
  unfold Remainder at r
  intro c
  rcases c with c | c | c | c | c | c | c
  · have hm : x%67108864=162802284%67108864 := by rw [← r,Nat.mod_mod_of_dvd _ (show 67108864 ∣ 536870912 by decide)]
    omega
  · have hm : x%67108864=162802284%67108864 := by rw [← r,Nat.mod_mod_of_dvd _ (show 67108864 ∣ 536870912 by decide)]
    omega
  · have hm : x%134217728=162802284%134217728 := by rw [← r,Nat.mod_mod_of_dvd _ (show 134217728 ∣ 536870912 by decide)]
    omega
  · have hm : x%268435456=162802284%268435456 := by rw [← r,Nat.mod_mod_of_dvd _ (show 268435456 ∣ 536870912 by decide)]
    omega
  · have hm : x%268435456=162802284%268435456 := by rw [← r,Nat.mod_mod_of_dvd _ (show 268435456 ∣ 536870912 by decide)]
    omega
  · have hm : x%536870912=162802284%536870912 := by rw [← r,Nat.mod_mod_of_dvd _ (show 536870912 ∣ 536870912 by decide)]
    omega
  · have hm : x%268435456=162802284%268435456 := by rw [← r,Nat.mod_mod_of_dvd _ (show 268435456 ∣ 536870912 by decide)]
    omega
theorem oddResidue {e : Nat} (od : e%2=1) : (3^12*e)%2=1 := by rw [Nat.mul_mod,od]
private theorem threeOfOdd {n : Nat} (h : n%2=1) (ne : n%4≠1) : n%4=3 := by omega
theorem classify {x h p d e : Nat} (hr : h=10 ∨ h=11 ∨ h=12) (pr : p=1 ∨ p=3)
    (g : Historical x h p d e) :
    Covered x ∨ (Remainder x ∧ h=12 ∧ p=3 ∧ (3^12*e)%4=3) := by
  have odd := oddResidue g.2.2.2.2.2
  rcases hr with rfl | rfl | rfl <;> rcases pr with rfl | rfl
  · have c := select1 ⟨g,odd⟩
    exact Or.inl (Or.inl c)
  · have c := select2 ⟨g,odd⟩
    exact Or.inl (Or.inr (Or.inl c))
  · by_cases one : (3^12*e)%4=1
    · have c := select5 ⟨g,one⟩
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c)))))
    · have c := select7 ⟨g,threeOfOdd odd one⟩
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (c)))))))
  · have c := select3 ⟨g,odd⟩
    exact Or.inl (Or.inr (Or.inr (Or.inl c)))
  · have c := select4 ⟨g,odd⟩
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl c))))
  · by_cases one : (3^12*e)%4=1
    · have c := select6 ⟨g,one⟩
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c))))))
    · have three := threeOfOdd odd one
      exact Or.inr ⟨select8 ⟨g,three⟩,rfl,rfl,three⟩
theorem transfer {x : Nat} (c : Covered x) (ih : LocalIH x) : Transfer (w x) := by
  rcases c with c | c | c | c | c | c | c
  · have hx : x=Family1.t (x/67108864) := by unfold Family1.t; rw [← c,Nat.mod_add_div]
    generalize x/67108864=j at hx
    subst x
    exact Family1.transfer j ih
  · have hx : x=Family2.t (x/67108864) := by unfold Family2.t; rw [← c,Nat.mod_add_div]
    generalize x/67108864=j at hx
    subst x
    exact Family2.transfer j ih
  · have hx : x=Family3.t (x/134217728) := by unfold Family3.t; rw [← c,Nat.mod_add_div]
    generalize x/134217728=j at hx
    subst x
    exact Family3.transfer j ih
  · have hx : x=Family4.t (x/268435456) := by unfold Family4.t; rw [← c,Nat.mod_add_div]
    generalize x/268435456=j at hx
    subst x
    exact Family4.transfer j ih
  · have hx : x=Family5.t (x/268435456) := by unfold Family5.t; rw [← c,Nat.mod_add_div]
    generalize x/268435456=j at hx
    subst x
    exact Family5.transfer j ih
  · have hx : x=Family6.t (x/536870912) := by unfold Family6.t; rw [← c,Nat.mod_add_div]
    generalize x/536870912=j at hx
    subst x
    exact Family6.transfer j ih
  · have hx : x=Family7.t (x/268435456) := by unfold Family7.t; rw [← c,Nat.mod_add_div]
    generalize x/268435456=j at hx
    subst x
    exact Family7.transfer j ih
theorem complement {x : Nat} :
    (∃ d e, Historical x 12 3 d e ∧ (3^12*e)%4=3) ↔ ∃ j, x=162802284+2^29*j := by
  constructor
  · rintro ⟨d,e,g,hl⟩
    have hm := select8 ⟨g,hl⟩
    exact ⟨x/536870912,by rw [← hm]; exact (Nat.mod_add_div _ _).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,_,Family8.producer j⟩
theorem selector {x h p d e : Nat} (hr : h=10 ∨ h=11 ∨ h=12) (pr : p=1 ∨ p=3)
    (g : Historical x h p d e) :
    (¬ Covered x ↔ Remainder x) ∧ (¬ Remainder x → LocalIH x → Transfer (w x)) := by
  have cases' := classify hr pr g
  exact ⟨⟨fun nc => (cases'.resolve_left nc).1,disjoint⟩,
    fun nr => transfer (cases'.resolve_right (fun hr' => nr hr'.1))⟩
end Base0SevenSelector
