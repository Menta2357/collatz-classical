import P5R3S5

namespace CollatzCharacterBridge.P5D1Structure

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

open A2Header (Physical)
open StagedCylinder (Segment)

theorem power_factor (n r : Nat) (hr : r≤n) : 2^n=2^r*2^(n-r) := by
  rw [←Nat.pow_add]
  congr 1
  omega

theorem power_ne_five (n : Nat) : (2:Nat)^n≠5 := by
  intro h
  by_cases hn : n=0
  · rw [hn] at h
    omega
  · rw [power_factor n 1 (by omega)] at h
    omega

/-- This excludes only the stated uniform short affine template. -/
theorem short_compensation_impossible (e f s : Nat)
    (he : 1≤e) (hf : 1≤f) (_hs : 1≤s) :
    2^s≠30+3*2^e+2^(e+f) := by
  intro h
  have hlower : 30≤(2:Nat)^s := by
    rw [h]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hs3 : 3≤s := by
    by_cases hn : 3≤s
    · exact hn
    · have hp : (2:Nat)^s≤2^2 := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
      have hp4 : (2:Nat)^s≤4 := hp
      have hbad : (30:Nat)≤4 := Nat.le_trans hlower hp4
      omega
  by_cases he2 : 2≤e
  · rw [power_factor s 2 (by omega),power_factor e 2 he2,
      power_factor (e+f) 2 (by omega)] at h
    omega
  · have he1 : e=1 := by omega
    rw [he1] at h
    by_cases hf1 : f=1
    · rw [hf1] at h
      rw [power_factor s 3 hs3] at h
      have hh : (2:Nat)^(s-3)=5 := by omega
      exact power_ne_five (s-3) hh
    · rw [power_factor s 3 hs3,power_factor (1+f) 3 (by omega)] at h
      omega

theorem factor_segment {x a y : Nat}
    (hx : 0<x) (hxo : x%2=1) (hy : 0<y) (hyo : y%2=1)
    (ha : 0<a) (hf : 3*x+1=2^a*y) : Segment x y 1 a 1 :=
  ⟨Physical.edge hx hxo hy hyo ha hf,hf.symm⟩

theorem even_numerator_factor (n : Nat) (hn : 0<n) (hmod : n%2=0) :
    ∃ s : Nat, 1≤s ∧ n=2^s*oddPart n := by
  obtain ⟨s,hs⟩ := oddPart_factor n hn
  have ho := (oddPart_pos_and_odd n hn).2
  by_cases hz : s=0
  · rw [hz] at hs
    simp only [Nat.pow_zero,Nat.one_mul] at hs
    omega
  · exact ⟨s,by omega,hs⟩

def firstResource (x : Nat) : Nat := 6*(x+1)+1
def secondResource (x : Nat) : Nat := 4*(x+1)
def U (h : Nat) : Nat := 307+2125764*h
def A (h : Nat) : Nat := 36*U h-7
def V (h : Nat) : Nat := 461+3188646*h
def W (h : Nat) : Nat := oddPart (9*V h-7)

theorem initial_data (h : Nat) :
    0<U h ∧ U h%2=1 ∧ 0<A h ∧ A h%2=1 ∧
    3≤V h ∧ V h%2=1 ∧ 3*U h+1=2*V h ∧
    3*A h+1=8*(9*V h-7) ∧ 0<9*V h-7 ∧ (9*V h-7)%2=0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp only [U,A,V]
  all_goals omega

theorem initial_resource (h : Nat) :
    firstResource (U h)=secondResource (V h)+1 := by
  simp only [firstResource,secondResource,U,V]
  omega

theorem initial_kernel (h : Nat) :
    ∃ s : Nat, 1≤s ∧ Segment (U h) (V h) 1 1 1 ∧
      Segment (A h) (W h) 1 (s+3) 1 ∧ 9*V h=2^s*W h+7 := by
  have hd := initial_data h
  obtain ⟨s,hs,hf⟩ := even_numerator_factor (9*V h-7) hd.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2
  have hu : Segment (U h) (V h) 1 1 1 :=
    factor_segment hd.1 hd.2.1 (by omega) hd.2.2.2.2.2.1 (by decide) hd.2.2.2.2.2.2.1
  have hw := oddPart_pos_and_odd (9*V h-7) hd.2.2.2.2.2.2.2.2.1
  have ha : 3*A h+1=2^(s+3)*W h := by
    rw [hd.2.2.2.2.2.2.2.1,hf,Nat.pow_add 2 s 3]
    change 8*(2^s*W h)=(2^s*8)*W h
    ac_rfl
  have hsour : Segment (A h) (W h) 1 (s+3) 1 :=
    factor_segment hd.2.2.1 hd.2.2.2.1 hw.1 hw.2 (by omega) ha
  exact ⟨s,hs,hu,hsour,by change 9*V h=2^s*oddPart (9*V h-7)+7; omega⟩

theorem initial_histories {h s N w jN SN BN jF SF BF : Nat}
    (hU : Segment (U h) (V h) 1 1 1) (hA : Segment (A h) (W h) 1 (s+3) 1)
    (original : Segment N (U h) jN SN BN) (source : Segment w (A h) jF SF BF) :
    Segment N (V h) (jN+1) (SN+1) (3*BN+2^SN) ∧
    Segment w (W h) (jF+1) (SF+(s+3)) (3*BF+2^SF) := by
  constructor
  · simpa only [Nat.pow_one,Nat.one_mul] using P5R3S5.transport original hU
  · simpa only [Nat.pow_one,Nat.one_mul] using P5R3S5.transport source hA

/-- The entire physical (2,1) prefix for a negative7 shift. -/
theorem negative_pair (a : Nat) (ha : 0<a) :
    Physical (16*a-7) 2 3 (18*a-7) := by
  have h1 : Physical (16*a-7) 1 2 (12*a-5) := by
    apply Physical.edge <;> omega
  have h2 : Physical (12*a-5) 1 1 (18*a-7) := by
    apply Physical.edge <;> omega
  exact Physical.append h1 h2

theorem negative_pair_prefix (r c z : Nat) (hz : 0<z) :
    Physical (2^(3*r+c+1)*z-7) (2*r) (3*r) (2^(c+1)*9^r*z-7) := by
  induction r generalizing z with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.mul_one] using
      Physical.refl (2^(c+1)*z-7)
  | succ r ih =>
    let a := 2^(3*r+c)*z
    have ha : 0<a := Nat.mul_pos (Nat.pow_pos (by decide)) hz
    have hl : 2^(3*(r+1)+c+1)*z=16*a := by
      rw [show 3*(r+1)+c+1=(3*r+c)+4 by omega,Nat.pow_add 2 (3*r+c) 4]
      change (2^(3*r+c)*16)*z=16*(2^(3*r+c)*z)
      ac_rfl
    have hm : 18*a=2^(3*r+c+1)*(9*z) := by
      rw [Nat.pow_add 2 (3*r+c) 1]
      change (2*9)*(2^(3*r+c)*z)=(2^(3*r+c)*2)*(9*z)
      ac_rfl
    have ho : 2^(c+1)*9^r*(9*z)=2^(c+1)*9^(r+1)*z := by
      rw [Nat.pow_succ 9 r]
      ac_rfl
    have hp := negative_pair a ha
    rw [hm] at hp
    have hh := Physical.append hp (ih (9*z) (by omega))
    rw [←hl,ho,show 2+2*r=2*(r+1) by omega,show 3+3*r=3*(r+1) by omega] at hh
    exact hh

theorem shifted_book (x y m n : Nat) (hscaled : m*(y+7)=n*(x+7)) (hmn : m≤n) :
    m*y=n*x+7*(n-m) := by
  have hb := Nat.mul_le_mul_left 7 hmn
  have hc : 7*(n-m)+7*m=7*n := by rw [Nat.mul_sub_left_distrib]; omega
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm m 7,Nat.mul_comm n 7] at hscaled
  omega

theorem negative_pair_book (r c z : Nat) (hz : 9≤z) :
    8^r*(2^(c+1)*9^r*z-7)=9^r*(2^(3*r+c+1)*z-7)+7*(9^r-8^r) := by
  have hp : 2^(3*r+c+1)=8^r*2^(c+1) := by
    rw [show 3*r+c+1=3*r+(c+1) by omega,Nat.pow_add,Nat.pow_mul]
  have h1 : 1≤2^(3*r+c+1) := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have h2 : 1≤2^(c+1)*9^r := Nat.succ_le_of_lt
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have hb1 := Nat.mul_le_mul_right z h1
  have hb2 := Nat.mul_le_mul_right z h2
  have hx : (2^(3*r+c+1)*z-7)+7=2^(3*r+c+1)*z := by omega
  have hy : (2^(c+1)*9^r*z-7)+7=2^(c+1)*9^r*z := by omega
  apply shifted_book _ _ _ _ _ (Nat.pow_le_pow_left (by decide : (8:Nat)≤9) r)
  rw [hx,hy,hp]
  ac_rfl

theorem negative_pair_segment (r c z : Nat) (hz : 9≤z) :
    Segment (2^(3*r+c+1)*z-7) (2^(c+1)*9^r*z-7) (2*r) (3*r) (7*(9^r-8^r)) := by
  refine ⟨negative_pair_prefix r c z (by omega),?_⟩
  simpa only [Nat.pow_mul] using negative_pair_book r c z hz

theorem no_more_pair {x c z : Nat} (hc : c≤2) (hz : z%2=1)
    (he : x+7=2^(c+1)*z) : x%16≠9 := by
  intro hx
  have hs : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases hs with hs | hs | hs <;> subst c <;> omega

theorem pair_guard_needed {x y z : Nat} (hz : z%2=1)
    (h1 : 3*x+1=4*y) (h2 : 3*y+1=2*z) : x%16=9 := by omega

def X (k : Nat) : Nat := step (V (2*k))
def weakY (k : Nat) : Nat := oddPart (9*X k-7)
def strongY (k e : Nat) : Nat := 9*2^(e-2)*X k-7
def compressedY (k q c : Nat) : Nat := 2^(c+1)*9^(q+1)*X k-7

theorem even_data (k : Nat) :
    3≤V (2*k) ∧ V (2*k)%4=1 ∧ 0<W (2*k) ∧ W (2*k)%2=1 ∧
    2*W (2*k)+7=9*V (2*k) := by
  have hf : 9*V (2*k)-7=2*(2071+28697814*k) := by simp only [V]; omega
  have hw : W (2*k)=2071+28697814*k := by
    unfold W
    rw [hf,oddPart_double,oddPart_of_odd (by omega : (2071+28697814*k)%2=1)]
  rw [hw]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals try simp only [V]
  all_goals omega

theorem even_pivot_factor (k : Nat) : ∃ e : Nat, 2≤e ∧ 3*V (2*k)+1=2^e*X k := by
  have hd := even_data k
  have ho : V (2*k)%2=1 := by omega
  obtain ⟨e,he,hf⟩ := P5R3S5.actual_step_factor (V (2*k)) ho
  change 3*V (2*k)+1=2^e*X k at hf
  have hx : X k%2=1 := step_odd _
  have he2 : 2≤e := by
    by_cases hn : 2≤e
    · exact hn
    · have h1 : e=1 := by omega
      rw [h1] at hf
      omega
  exact ⟨e,he2,hf⟩

structure WeakCertificate (k s : Nat) : Prop where
  s_ge : 1≤s
  original : Segment (V (2*k)) (X k) 1 2 1
  source : Segment (W (2*k)) (weakY k) 1 (s+1) 1
  renewed : 9*X k=2^s*weakY k+7
  rank : secondResource (X k)<secondResource (V (2*k))

theorem weak_kernel (k : Nat) (hf : 3*V (2*k)+1=2^2*X k) :
    ∃ s : Nat, WeakCertificate k s := by
  have hd := even_data k
  have hx : 0<X k ∧ X k%2=1 := ⟨step_pos _,step_odd _⟩
  have hn : 0<9*X k-7 ∧ (9*X k-7)%2=0 := by omega
  obtain ⟨s,hs,hg⟩ := even_numerator_factor (9*X k-7) hn.1 hn.2
  have hy := oddPart_pos_and_odd (9*X k-7) hn.1
  have hsource : 3*W (2*k)+1=2^(s+1)*weakY k := by
    have h2 : 3*W (2*k)+1=2*(9*X k-7) := by omega
    rw [h2,hg,Nat.pow_succ]
    change 2*(2^s*weakY k)=(2^s*2)*weakY k
    ac_rfl
  have ho : V (2*k)%2=1 := by omega
  exact ⟨s,hs,factor_segment (by omega) ho hx.1 hx.2 (by decide) hf,
    factor_segment hd.2.2.1 hd.2.2.2.1 hy.1 hy.2 (by omega) hsource,
    by change 9*X k=2^s*oddPart (9*X k-7)+7; omega,
    by simp only [secondResource]; omega⟩

structure StrongCertificate (k e q c : Nat) : Prop where
  e_ge : 3≤e
  c_le : c≤2
  split : e-2=3*q+c+1
  original : Segment (V (2*k)) (X k) 1 e 1
  source_first : Segment (W (2*k)) (strongY k e) 1 1 1
  compression : Segment (strongY k e) (compressedY k q c) (2*q) (3*q) (7*(9^q-8^q))
  terminal_shape : compressedY k q c+7=2^(c+1)*9^(q+1)*X k
  maximal : compressedY k q c%16≠9
  rank : firstResource (X k)<secondResource (V (2*k))

theorem strong_kernel (k e : Nat) (he : 3≤e)
    (hf : 3*V (2*k)+1=2^e*X k) :
    ∃ q c : Nat, StrongCertificate k e q c := by
  have hd := even_data k
  have hx : 0<X k ∧ X k%2=1 := ⟨step_pos _,step_odd _⟩
  let q := (e-3)/3
  let c := (e-3)%3
  have hc : c≤2 := by have hh := Nat.mod_lt (e-3) (by decide : 0<3); dsimp only [c]; omega
  have hdiv := Nat.mod_add_div (e-3) 3
  have hsplit : e-2=3*q+c+1 := by dsimp only [q,c]; omega
  have hexp : 2^e=4*2^(e-2) := by rw [power_factor e 2 (by omega)]
  have hy : 0<strongY k e ∧ strongY k e%2=1 := by
    have hp : 2^(e-2)=2*2^((e-2)-1) := power_factor (e-2) 1 (by omega)
    have hpos : 0<(2:Nat)^((e-2)-1) := Nat.pow_pos (by decide)
    have hprod : 0<2^((e-2)-1)*X k := Nat.mul_pos hpos hx.1
    have hmul : 9*(2*2^((e-2)-1))*X k=18*(2^((e-2)-1)*X k) := by
      change 9*(2*2^((e-2)-1))*X k=(9*2)*(2^((e-2)-1)*X k)
      ac_rfl
    simp only [strongY]
    rw [hp,hmul]
    omega
  have hsource : 3*W (2*k)+1=2^1*strongY k e := by
    have hf' : 3*V (2*k)+1=4*(2^(e-2)*X k) := by rw [hf,hexp,Nat.mul_assoc]
    have hy' : strongY k e=9*(2^(e-2)*X k)-7 := by simp only [strongY]; rw [Nat.mul_assoc]
    have hz : 0<2^(e-2)*X k := Nat.mul_pos (Nat.pow_pos (by decide)) hx.1
    rw [hy']
    omega
  have hprefix := negative_pair_segment q c (9*X k) (by omega)
  have hin : 2^(3*q+c+1)*(9*X k)-7=strongY k e := by
    rw [←hsplit]
    simp only [strongY]
    congr 1
    ac_rfl
  have hout : 2^(c+1)*9^q*(9*X k)-7=compressedY k q c := by
    simp only [compressedY]
    rw [Nat.pow_succ 9 q]
    congr 1
    ac_rfl
  rw [hin,hout] at hprefix
  have hcoef : 0<2^(c+1)*9^(q+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hlarge : 9≤2^(c+1)*9^(q+1)*X k := by
    have hn : 9≤9^(q+1) := Nat.pow_le_pow_right (by decide : 0<9) (by omega : 1≤q+1)
    have hp : 1≤2^(c+1) := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
    have h1 := Nat.mul_le_mul_right (9^(q+1)) hp
    have h2 := Nat.mul_le_mul_left (2^(c+1)*9^(q+1)) (by omega : 1≤X k)
    omega
  have hshape : compressedY k q c+7=2^(c+1)*9^(q+1)*X k := by simp only [compressedY]; omega
  have hodd : (9^(q+1)*X k)%2=1 := by
    rw [Nat.mul_mod,Nat.pow_mod]
    simp [hx.2]
  have hshape' : compressedY k q c+7=2^(c+1)*(9^(q+1)*X k) := by
    rw [hshape]
    ac_rfl
  have hbound : 8*X k≤3*V (2*k)+1 := by
    have hp : 8≤(2:Nat)^e := Nat.pow_le_pow_right (by decide : 0<2) he
    have hh := Nat.mul_le_mul_right (X k) hp
    rw [←hf] at hh
    exact hh
  have ho : V (2*k)%2=1 := by omega
  exact ⟨q,c,he,hc,hsplit,factor_segment (by omega) ho hx.1 hx.2 (by omega) hf,
    factor_segment hd.2.2.1 hd.2.2.2.1 hy.1 hy.2 (by decide) hsource,hprefix,
    hshape,no_more_pair hc hodd hshape',by simp only [firstResource,secondResource]; omega⟩

theorem even_outcome (k : Nat) :
    (∃ s : Nat, WeakCertificate k s) ∨ (∃ e q c : Nat, StrongCertificate k e q c) := by
  obtain ⟨e,he,hf⟩ := even_pivot_factor k
  by_cases h2 : e=2
  · left
    subst e
    exact weak_kernel k hf
  · right
    obtain ⟨q,c,hc⟩ := strong_kernel k e (by omega) hf
    exact ⟨e,q,c,hc⟩

theorem weak_histories {k s N w jN SN BN jF SF BF : Nat} (hc : WeakCertificate k s)
    (original : Segment N (V (2*k)) jN SN BN) (source : Segment w (W (2*k)) jF SF BF) :
    Segment N (X k) (jN+1) (SN+2) (3*BN+2^SN) ∧
    Segment w (weakY k) (jF+1) (SF+(s+1)) (3*BF+2^SF) := by
  constructor
  · simpa only [Nat.pow_one,Nat.one_mul] using P5R3S5.transport original hc.original
  · simpa only [Nat.pow_one,Nat.one_mul] using P5R3S5.transport source hc.source

theorem strong_source_tail {k e q c : Nat} (hc : StrongCertificate k e q c) :
    Segment (W (2*k)) (compressedY k q c) (1+2*q) (1+3*q)
      (3^(2*q)+2*(7*(9^q-8^q))) := by
  simpa only [Nat.mul_one,Nat.pow_one] using StagedCylinder.compose hc.source_first hc.compression

theorem strong_no_further_pair {k e q c : Nat} (hc : StrongCertificate k e q c) :
    ¬∃ y z : Nat, z%2=1 ∧ 3*compressedY k q c+1=4*y ∧ 3*y+1=2*z := by
  rintro ⟨y,z,hz,h1,h2⟩
  exact hc.maximal (pair_guard_needed hz h1 h2)

theorem strong_histories {k e q c N w jN SN BN jF SF BF : Nat}
    (hc : StrongCertificate k e q c)
    (original : Segment N (V (2*k)) jN SN BN) (source : Segment w (W (2*k)) jF SF BF) :
    Segment N (X k) (jN+1) (SN+e) (3*BN+2^SN) ∧
    Segment w (compressedY k q c) (jF+(1+2*q)) (SF+(1+3*q))
      (3^(1+2*q)*BF+(3^(2*q)+2*(7*(9^q-8^q)))*2^SF) := by
  constructor
  · simpa only [Nat.pow_one,Nat.one_mul] using P5R3S5.transport original hc.original
  · exact P5R3S5.transport source (strong_source_tail hc)

theorem odd_phase (h : Nat) (hh : h%2=1) :
    V h%4=3 ∧ 4 ∣ 9*V h-7 := by
  have h1 : V h%4=3 := by simp only [V]; omega
  exact ⟨h1,(by refine ⟨(9*V h-7)/4,?_⟩; omega)⟩

def oddD (k : Nat) : Nat := 23915537+38263752*k
def oddX (k : Nat) : Nat := 17936653+28697814*k
def oddW (k : Nat) : Nat := 35873303+57395628*k
def oddZ (k : Nat) : Nat := 53809955+86093442*k

theorem odd_front_edges (k : Nat) :
    Physical (U (5+8*k)) 1 1 (V (5+8*k)) ∧
    Physical (V (5+8*k)) 1 1 (oddD k) ∧ Physical (oddD k) 1 2 (oddX k) ∧
    Physical (A (5+8*k)) 1 5 (oddW k) ∧ Physical (oddW k) 1 1 (oddZ k) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals apply Physical.edge
  all_goals try simp only [U,V,A,oddD,oddX,oddW,oddZ]
  all_goals omega

theorem odd_front_original (k : Nat) : Segment (U (5+8*k)) (oddX k) 3 4 19 := by
  have h := odd_front_edges k
  have e1 : Segment (U (5+8*k)) (V (5+8*k)) 1 1 1 := by
    refine ⟨h.1,?_⟩
    simp only [U,V]
    omega
  have e2 : Segment (V (5+8*k)) (oddD k) 1 1 1 := by
    refine ⟨h.2.1,?_⟩
    simp only [V,oddD]
    omega
  have e3 : Segment (oddD k) (oddX k) 1 2 1 := by
    refine ⟨h.2.2.1,?_⟩
    simp only [oddD,oddX]
    omega
  exact StagedCylinder.compose (StagedCylinder.compose e1 e2) e3

theorem odd_front_source (k : Nat) : Segment (A (5+8*k)) (oddZ k) 2 6 35 := by
  have h := odd_front_edges k
  have e1 : Segment (A (5+8*k)) (oddW k) 1 5 1 := by
    refine ⟨h.2.2.2.1,?_⟩
    simp only [A,U,oddW]
    omega
  have e2 : Segment (oddW k) (oddZ k) 1 1 1 := by
    refine ⟨h.2.2.2.2,?_⟩
    simp only [oddW,oddZ]
    omega
  exact StagedCylinder.compose e1 e2

theorem odd_front_relation (k : Nat) :
    oddZ k=3*oddX k-4 ∧ V (5+8*k)<oddX k ∧ U (5+8*k)<V (5+8*k) := by
  refine ⟨?_,?_,?_⟩
  all_goals simp only [oddZ,oddX,V,U]
  all_goals omega

theorem odd_front_histories {k N w jN SN BN jF SF BF : Nat}
    (original : Segment N (U (5+8*k)) jN SN BN)
    (source : Segment w (A (5+8*k)) jF SF BF) :
    Segment N (oddX k) (jN+3) (SN+4) (27*BN+19*2^SN) ∧
    Segment w (oddZ k) (jF+2) (SF+6) (9*BF+35*2^SF) :=
  ⟨P5R3S5.transport original (odd_front_original k),P5R3S5.transport source (odd_front_source k)⟩

def heightC : Nat := 3440278597055
def heightD : Nat := 486*heightC+13489*2^40

/-- Cleared integer parent equations; no equality of histories is
    inferred from the affine equations. The actual U history is a
    separate field, retaining its same originalN and additive. -/
structure HeightEntry (N Bpref Q U a BU : Nat) : Prop where
  a_ge : 4≤a
  N_large : 6400<N
  parent_guard : 3*Bpref+1<4*N
  Q_book : 2^(a+40)*Q=3^(a+18)*(Bpref+1)+heightC*2^(a+1)
  U_book : 2^16*U=243*Q+13489
  original : Segment N U (a+85) (a+154) BU

theorem constant_U (a : Nat) :
    243*(heightC*2^(a+1))+13489*2^(a+40)=heightD*2^a := by
  rw [Nat.pow_add 2 a 1,Nat.pow_add 2 a 40]
  change 243*(heightC*(2^a*2))+13489*(2^a*2^40)=
    ((243*2)*heightC+13489*2^40)*2^a
  rw [Nat.add_mul]
  congr 1 <;> ac_rfl

theorem coefficient3 (a : Nat) : 243*3^(a+18)=3^(a+23) := by
  change 3^5*3^(a+18)=3^(a+23)
  rw [←Nat.pow_add]
  congr 1
  omega

theorem cleared_U {N Bpref Q U a BU : Nat} (he : HeightEntry N Bpref Q U a BU) :
    2^(a+56)*U=3^(a+23)*(Bpref+1)+heightD*2^a := by
  have hp : 2^(a+56)=2^(a+40)*2^16 := by rw [←Nat.pow_add]
  calc
    _ = 2^(a+40)*(2^16*U) := by rw [hp,Nat.mul_assoc]
    _ = 2^(a+40)*(243*Q+13489) := by rw [he.U_book]
    _ = 243*(2^(a+40)*Q)+13489*2^(a+40) := by
      rw [Nat.mul_add,Nat.mul_left_comm (2^(a+40)) 243 Q,Nat.mul_comm (2^(a+40)) 13489]
    _ = 243*(3^(a+18)*(Bpref+1))+
        (243*(heightC*2^(a+1))+13489*2^(a+40)) := by rw [he.Q_book,Nat.mul_add]; omega
    _ = _ := by rw [←Nat.mul_assoc 243 (3^(a+18)) (Bpref+1),coefficient3,constant_U]

theorem coefficient_down (b : Nat) : ∀ a : Nat, a≤b →
    8*3^(b+24)<7*2^(b+57) → 8*3^(a+24)<7*2^(a+57) := by
  induction b with
  | zero =>
    intro a ha hb
    have h0 : a=0 := by omega
    subst a
    exact hb
  | succ b ih =>
    intro a ha hb
    by_cases hh : a=b+1
    · simpa only [hh] using hb
    · have hp : 8*3^(b+24)<7*2^(b+57) := by
        rw [show b+1+24=(b+24)+1 by omega,show b+1+57=(b+57)+1 by omega,
          Nat.pow_succ 3 (b+24),Nat.pow_succ 2 (b+57)] at hb
        omega
      exact ih a (by omega) hp

theorem low_coefficient (a : Nat) (ha : a≤32) :
    8*3^(a+24)<7*2^(a+57) :=
  coefficient_down 32 a ha (by decide)

theorem high_coefficient_aux (n : Nat) : (2:Nat)^(n+187)<3^(n+118) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+187=(n+187)+1 by omega,show n+1+118=(n+118)+1 by omega,
      Nat.pow_succ 2 (n+187),Nat.pow_succ 3 (n+118)]
    omega

theorem high_coefficient (a : Nat) (ha : 33≤a) : (2:Nat)^(a+154)<3^(a+85) := by
  have hp := high_coefficient_aux (a-33)
  rw [show a-33+187=a+154 by omega,show a-33+118=a+85 by omega] at hp
  exact hp

theorem low_algebra (p A C U N : Nat) (_hp : 0<p) (hN : 3≤N)
    (hu : p*U<A*N+C) (hA : 8*A≤7*p) (hC : 4*C<p) : U<N := by
  have h1 := Nat.mul_lt_mul_of_pos_left hu (by decide : 0<8)
  rw [Nat.mul_add] at h1
  have h2 := Nat.mul_le_mul_right N hA
  rw [Nat.mul_assoc,Nat.mul_assoc] at h2
  have h3 := Nat.mul_le_mul_left p (by omega : 2≤N)
  have hcn : 8*C<p*N := by omega
  have hs : 8*(p*U)<8*(p*N) := by omega
  by_cases hn : U<N
  · exact hn
  · have hm := Nat.mul_le_mul_left (8*p) (by omega : N≤U)
    rw [Nat.mul_assoc,Nat.mul_assoc] at hm
    omega

theorem height_upper {N Bpref Q U a BU : Nat} (he : HeightEntry N Bpref Q U a BU) :
    2^(a+57)*U<3^(a+24)*N+2*(heightD*2^a) := by
  have hb : 2*(Bpref+1)<3*N := by have h1 := he.parent_guard; have h2 := he.N_large; omega
  have hm := Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos (by decide : 0<3) : 0<3^(a+23))
  have h3 : 3^(a+23)*3=3^(a+24) := by rw [←Nat.pow_succ]
  rw [Nat.mul_left_comm (3^(a+23)) 2 (Bpref+1),←Nat.mul_assoc (3^(a+23)) 3 N,h3] at hm
  have h2 : 2^(a+57)*U=2*(2^(a+56)*U) := by
    rw [show a+57=(a+56)+1 by omega,Nat.pow_succ 2 (a+56)]
    exact (Nat.mul_assoc _ _ _).trans (Nat.mul_left_comm _ _ _)
  rw [h2,cleared_U he,Nat.mul_add]
  exact Nat.add_lt_add_right hm _

theorem height_constant (a : Nat) : 4*(2*(heightD*2^a))<2^(a+57) := by
  have hb : 8*heightD<(2:Nat)^57 := by decide
  calc
    _ = (8*heightD)*2^a := by
      change 4*(2*(heightD*2^a))=((4*2)*heightD)*2^a
      ac_rfl
    _ < 2^57*2^a := Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide))
    _ = _ := by rw [←Nat.pow_add]; congr 1; omega

theorem height_low {N Bpref Q U a BU : Nat} (he : HeightEntry N Bpref Q U a BU)
    (ha : a≤32) : U<N :=
  low_algebra (2^(a+57)) (3^(a+24)) (2*(heightD*2^a)) U N
    (Nat.pow_pos (by decide)) (by have hh := he.N_large; omega) (height_upper he)
    (Nat.le_of_lt (low_coefficient a ha)) (height_constant a)

theorem height_high {N Bpref Q U a BU : Nat} (he : HeightEntry N Bpref Q U a BU)
    (ha : 33≤a) : N<U := by
  have hn : 0<N := by have h1 := he.N_large; omega
  have hcoef := high_coefficient a ha
  have hm := Nat.mul_lt_mul_of_pos_right hcoef hn
  have hb := he.original.book
  by_cases hh : N<U
  · exact hh
  · have hu := Nat.mul_le_mul_left (2^(a+154)) (by omega : U≤N)
    omega

theorem height_threshold {N Bpref Q U a BU : Nat} (he : HeightEntry N Bpref Q U a BU) :
    (U<N ↔ a≤32) ∧ (33≤a → N<U) := by
  refine ⟨⟨?_,height_low he⟩,height_high he⟩
  intro hu
  by_cases hn : a≤32
  · exact hn
  · have hh := height_high he (by omega : 33≤a)
    omega


#print axioms power_factor
#print axioms power_ne_five
#print axioms short_compensation_impossible
#print axioms factor_segment
#print axioms even_numerator_factor
#print axioms initial_data
#print axioms initial_resource
#print axioms initial_kernel
#print axioms initial_histories
#print axioms negative_pair
#print axioms negative_pair_prefix
#print axioms shifted_book
#print axioms negative_pair_book
#print axioms negative_pair_segment
#print axioms no_more_pair
#print axioms pair_guard_needed
#print axioms even_data
#print axioms even_pivot_factor
#print axioms weak_kernel
#print axioms strong_kernel
#print axioms even_outcome
#print axioms weak_histories
#print axioms strong_source_tail
#print axioms strong_no_further_pair
#print axioms strong_histories
#print axioms odd_phase
#print axioms odd_front_edges
#print axioms odd_front_original
#print axioms odd_front_source
#print axioms odd_front_relation
#print axioms odd_front_histories
#print axioms constant_U
#print axioms coefficient3
#print axioms cleared_U
#print axioms coefficient_down
#print axioms low_coefficient
#print axioms high_coefficient_aux
#print axioms high_coefficient
#print axioms low_algebra
#print axioms height_upper
#print axioms height_constant
#print axioms height_low
#print axioms height_high
#print axioms height_threshold

end CollatzCharacterBridge.P5D1Structure
