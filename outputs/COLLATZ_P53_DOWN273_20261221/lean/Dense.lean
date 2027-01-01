import Std
/- A physical lemma with no convergence assumption. The parameter is refined
   to one infinite arithmetic progression, not chosen for every input. -/
namespace Entrance1107
set_option maxHeartbeats 1000000

def T (x : Nat) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def run : Nat → Nat → Nat
 | 0, x => x
 | n+1, x => run n (T x)

def Meet (x a y b : Nat) : Prop :=
  ∃ r d n : Nat, 0 < d ∧ ∀ s : Nat,
    run n (x+a*(r+d*s)) = run n (y+b*(r+d*s))

private def slope (x a : Nat) := if x%2=0 then a else 3*a

private theorem scale (x a s : Nat) :
    T (x+2*a*s) = T x + slope x a*s := by
  rw [Nat.mul_assoc]
  unfold T slope
  split <;> split <;> (try simp only [Nat.mul_assoc]) <;> omega

private theorem next (x a y b bit : Nat)
    (h : Meet (T (x+a*bit)) (slope (x+a*bit) a)
              (T (y+b*bit)) (slope (y+b*bit) b)) :
    Meet x a y b := by
  obtain ⟨r,d,n,hd,h⟩ := h
  refine ⟨bit+2*r,2*d,n+1,by omega,fun s => ?_⟩
  have move (z c : Nat) :
      z+c*(bit+2*r+2*d*s) = z+c*bit+2*c*(r+d*s) := by
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm c 2,Nat.add_assoc]
  rw [move,move y b,run,run,scale,scale]
  exact h s

private theorem flip {x a y b : Nat} (h : Meet x a y b) : Meet y b x a := by
  obtain ⟨r,d,n,hd,h⟩ := h
  exact ⟨r,d,n,hd,fun s => (h s).symm⟩

private theorem chooseBit (x a : Nat) (ha : a%2=1) (p : Nat) (hp : p ≤ 1) :
    ∃ b : Nat, (x+a*b)%2=p := by
  by_cases k : x%2=p
  · exact ⟨0,by simpa⟩
  · exact ⟨1,by rw [Nat.mul_one]; omega⟩

/-- Smaller arm u, larger arm 3u+e. Choosing common even steps strips
the powers of two in e. A final odd/even step equalizes slopes. -/
private theorem smaller (d : Nat)
    (ih : ∀ c, c < d → ∀ x a, a%2=1 → Meet x a (x+c) a)
    (e : Nat) (h : 0 < e) (l : e ≤ 2*d) (x a : Nat) (ha : a%2=1) :
    Meet x a (3*x+e) (3*a) := by
  induction e using Nat.strongRecOn generalizing x with
  | ind e rec =>
    obtain ⟨b,hb⟩ := chooseBit x a ha (e%2) (by omega)
    apply next x a (3*x+e) (3*a) b
    rw [show 3*x+e+3*a*b=3*(x+a*b)+e by rw [Nat.mul_assoc,Nat.mul_add]; omega]
    generalize x+a*b=u at hb ⊢
    by_cases pe : e%2=0
    · have hp : u%2=0 := by omega
      have hy : (3*u+e)%2=0 := by omega
      simp only [T,slope,hp,hy,if_true]
      rw [show (3*u+e)/2=3*(u/2)+e/2 by omega]
      exact rec (e/2) (by omega) (by omega) (by omega) (u/2)
    · have hp : u%2≠0 := by omega
      have hy : (3*u+e)%2=0 := by omega
      simp only [T,slope,hp,hy,if_true,if_false]
      rw [show (3*u+e)/2=(3*u+1)/2+e/2 by omega]
      exact ih (e/2) (by omega) _ _ (by omega)

private theorem same (d x a : Nat) (ha : a%2=1) : Meet x a (x+d) a := by
  induction d using Nat.strongRecOn generalizing x a with
  | ind d ih =>
    by_cases hz : d=0
    · subst d
      exact ⟨0,1,0,by decide,fun _ => rfl⟩
    obtain ⟨b,hb⟩ := chooseBit x a ha 0 (by decide)
    apply next x a (x+d) a b
    rw [show x+d+a*b=x+a*b+d by omega]
    generalize x+a*b=u at hb ⊢
    by_cases p : d%2=0
    · have hy : (u+d)%2=0 := by omega
      simp only [T,slope,hb,hy,if_true]
      rw [show (u+d)/2=u/2+d/2 by omega]
      exact ih (d/2) (by omega) _ _ ha
    · have hy : (u+d)%2≠0 := by omega
      simp only [T,slope,hb,hy,if_true,if_false]
      rw [show (3*(u+d)+1)/2=3*(u/2)+(3*d+1)/2 by omega]
      exact smaller d ih ((3*d+1)/2) (by omega) (by omega) (u/2) a ha

private theorem factor (d : Nat) (hd : 0 < d) :
    ∃ k w : Nat, d = 2^k * w ∧ w%2=1 := by
  induction d using Nat.strongRecOn with
  | ind d rec =>
    by_cases h : d%2=0
    · obtain ⟨k,w,hw,hodd⟩ := rec (d/2) (by omega) (by omega)
      exact ⟨k+1,w,by rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,←hw]; omega,hodd⟩
    · exact ⟨0,d,by simp,by omega⟩

private theorem odd (q a : Nat) (ha : a%2=1) : 3^q*a%2=1 := by
  induction q with
  | zero => simpa
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm _ 3,Nat.mul_assoc]
    omega

private def Apart (x y k : Nat) :=
  ∃ w : Nat, w%2=1 ∧ (x=y+2^k*w ∨ y=x+2^k*w)

private theorem distinct (x y : Nat) (ne : x≠y) : ∃ k, Apart x y k := by
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · obtain ⟨k,w,hw,ho⟩ := factor (y-x) (by omega)
    exact ⟨k,w,ho,Or.inr (by omega)⟩
  · obtain ⟨k,w,hw,ho⟩ := factor (x-y) (by omega)
    exact ⟨k,w,ho,Or.inl (by omega)⟩

private theorem diff (q : Nat)
    (ih : ∀ x a y : Nat, a%2=1 → Meet x a y (3^q*a))
    (k x a y : Nat) (ha : a%2=1) (hk : Apart x y k) :
    Meet x a y (3^(q+1)*a) := by
  induction k generalizing x y a with
  | zero =>
    obtain ⟨w,hw,hh⟩ := hk
    simp only [Nat.pow_zero,Nat.one_mul] at hh
    have bo := odd (q+1) a ha
    obtain ⟨bit,hx⟩ := chooseBit x a ha 1 (by decide)
    have hy : (y+3^(q+1)*a*bit)%2=0 := by
      have u : a*bit%2=bit%2 := by rw [Nat.mul_mod,ha]; simp
      have v : 3^(q+1)*a*bit%2=bit%2 := by rw [Nat.mul_mod,bo]; simp
      omega
    apply next x a y (3^(q+1)*a) bit
    simp only [slope,hx,hy,if_true,reduceCtorEq,if_false]
    rw [show 3^(q+1)*a=3^q*(3*a) by rw [Nat.pow_succ,Nat.mul_assoc]]
    exact ih _ _ _ (by omega)
  | succ k rec =>
    obtain ⟨w,hw,hh⟩ := hk
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at hh
    apply next x a y (3^(q+1)*a) 0
    simp only [Nat.mul_zero,Nat.add_zero]
    by_cases p : x%2=0
    · have h : y%2=0 := by omega
      simp only [slope,T,p,h,if_true]
      exact rec _ _ _ ha ⟨w,hw,by omega⟩
    · have h : y%2≠0 := by omega
      simp only [slope,T,p,h,if_false]
      rw [Nat.mul_left_comm 3 (3^(q+1))]
      apply rec _ _ _ (by omega)
      exact ⟨3*w,by omega,by rw [Nat.mul_left_comm (2^k) 3]; omega⟩

private theorem ordered (q x a y : Nat) (ha : a%2=1) : Meet x a y (3^q*a) := by
  induction q generalizing x a y with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    rcases Nat.le_total x y with h|h
    · obtain ⟨d,rfl⟩ := Nat.le.dest h
      exact same d x a ha
    · obtain ⟨d,rfl⟩ := Nat.le.dest h
      exact flip (same d y a ha)
  | succ q ih =>
    by_cases ne : x≠y
    · obtain ⟨k,h⟩ := distinct x y ne
      exact diff q ih k _ _ _ ha h
    · have hb := odd q a ha
      have hd : x+a ≠ y+3^(q+1)*a := by
        rw [Nat.pow_succ,Nat.mul_comm _ 3,Nat.mul_assoc]
        have hl : a≤3^q*a := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
        omega
      obtain ⟨k,h⟩ := distinct _ _ hd
      obtain ⟨r,d,n,p,hs⟩ := diff q ih k _ _ _ ha h
      refine ⟨1+r,d,n,p,fun s => ?_⟩
      simpa only [Nat.add_assoc,Nat.mul_add,Nat.mul_one] using hs s

private theorem arbitraryOdd (x y p q m : Nat) (hm : m%2=1) :
    Meet x (3^p*m) y (3^q*m) := by
  rcases Nat.le_total p q with h|h
  · obtain ⟨k,rfl⟩ := Nat.le.dest h
    rw [Nat.add_comm p k,Nat.pow_add,Nat.mul_assoc]
    exact ordered k _ _ _ (odd _ _ hm)
  · obtain ⟨k,rfl⟩ := Nat.le.dest h
    rw [Nat.add_comm q k,Nat.pow_add,Nat.mul_assoc]
    exact flip (ordered k _ _ _ (odd _ _ hm))

private theorem evenPart (k p x m : Nat) :
    ∃ r : Nat, slope x (3^p*(2^k*m)) = 3^r*(2^k*m) := by
  unfold slope
  split
  · exact ⟨p,rfl⟩
  · exact ⟨p+1,by rw [Nat.pow_succ,Nat.mul_comm _ 3,Nat.mul_assoc]⟩

private theorem scaleDown (k p q x y m : Nat) (hm : m%2=1) :
    Meet x (3^p*(2^k*m)) y (3^q*(2^k*m)) := by
  induction k generalizing x y p q with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    exact arbitraryOdd _ _ _ _ _ hm
  | succ k rec =>
    obtain ⟨i,hi⟩ := evenPart k p x m
    obtain ⟨j,hj⟩ := evenPart k q y m
    obtain ⟨r,d,n,hd,hs⟩ := rec i j (T x) (T y)
    refine ⟨r,d,n+1,hd,fun s => ?_⟩
    have e (h : Nat) : 3^h*(2^(k+1)*m) = 2*(3^h*(2^k*m)) := by
      rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.mul_left_comm (3^h) 2]
    rw [e p,e q,run,run,scale,scale,hi,hj]
    exact hs s

/-- On every prescribed progression with positive step, the two affine arms
    meet physically on an infinite subprogression at a single common time. -/
theorem subprogression (x y p q r m : Nat) (hm : 0 < m) :
    ∃ i d n : Nat, 0 < d ∧ ∀ s : Nat,
      run n (x+3^p*(r+m*(i+d*s))) = run n (y+3^q*(r+m*(i+d*s))) := by
  obtain ⟨k,w,hw,ho⟩ := factor m hm
  subst m
  obtain ⟨i,d,n,hd,h⟩ := scaleDown k p q (x+3^p*r) (y+3^q*r) w ho
  refine ⟨i,d,n,hd,fun s => ?_⟩
  simpa only [Nat.mul_add,Nat.add_assoc,Nat.mul_assoc] using h s

theorem suffix701 (r m : Nat) (hm : 0 < m) :
    ∃ i d n : Nat, 0 < d ∧ ∀ s : Nat,
      run n (33614432+387420489*(r+m*(i+d*s))) =
      run n (1708+19683*(r+m*(i+d*s))) := by
  exact subprogression 33614432 1708 18 9 r m hm
#print axioms subprogression
#print axioms suffix701
end Entrance1107
