import Front4bQ81C7Next

namespace CollatzCharacterBridge.Q81R5Historical

open StagedCylinder (Segment compose)
open A2SecondSwitchWordCompiler (ValWord total cost compile_word total_snoc cost_snoc)
open Front4bQ81C7Next (B67 X xAffine pivotHistory)

set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

def parameter (k : Nat) : Nat := 1007683442+2^31*k
def N (k : Nat) : Nat := 327011973360042097969616925075523440725119+
  696898287454081973172991196020261297061888*k
def Q (k : Nat) : Nat := 2693585613442562452319853659874369392181647+
  5740325596739895958780935860198836024639488*k
def Y (k : Nat) : Nat := 8191004745446370118465320675987022843267877+
  17455927136175424851782794958953454680082898*k
def Z (h : Nat) : Nat := 323960636904861318161958483767064868312841+
  1413930098030209412994406391675229829086714738*h

abbrev costQ : Nat := 45397844462690795803689291191222963539
abbrev costY : Nat := 78165352488271062445347782815864942240228457
abbrev costZ : Nat := 6446730218123606624633300451026413566122247481

private theorem affine_book {d f x₀ x₁ y₀ y₁ B : Nat}
    (base : d*y₀=f*x₀+B) (slope : d*y₁=f*x₁) (k : Nat) :
    d*(y₀+y₁*k)=f*(x₀+x₁*k)+B := by
  simp only [Nat.mul_add,←Nat.mul_assoc,base,slope]
  ac_rfl

private theorem affine_lt {a b c d : Nat} (base : a<c) (slope : b≤d) (k : Nat) :
    a+b*k<c+d*k := Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right k slope)

private theorem affine_le {a b c d : Nat} (base : a≤c) (slope : b≤d) (k : Nat) :
    a+b*k≤c+d*k := Nat.add_le_add base (Nat.mul_le_mul_right k slope)

private theorem affine_mod {a b m : Nat} (fixed : b%m=0) (k : Nat) :
    (a+b*k)%m=a%m := by
  rw [Nat.add_mod, Nat.mul_mod, fixed, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]

theorem seed_eq (k : Nat) : Front4bRowC7.seed (parameter k)=N k := by
  unfold Front4bRowC7.seed
  rw [Front4bRowEven.originalSeedFormula]
  simp only [parameter,Front4bRowC7.parameter,N,Nat.mul_add,←Nat.mul_assoc,
    Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,←Nat.add_assoc]

private theorem cut_affine (k : Nat) :
    X (parameter k)=373687163970964311155214164197375638211519+
      796368224499876842864966833760925074325504*k := by
  rw [xAffine]
  simp only [parameter,Nat.mul_add,←Nat.mul_assoc,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,
    ←Nat.add_assoc]

private def wordQ : List Nat := [1,1,1,1,1,2,1,2,2,1]
private def wordY : List Nat := wordQ ++ [1,1,1,4,3,1,1,1,1,1,1,2,1]

private theorem word_segment (word : List Nat) {x z k s B : Nat}
    (xp : 0<x) (xo : x%2=1) (zp : 0<z) (zo : z%2=1) (valid : ValWord word)
    (length : word.length=k) (clock : total word=s) (additive : cost word=B)
    (book : 2^s*z=3^k*x+B) : Segment x z k s B := by
  have align : 2^total word*z=3^word.length*x+cost word := by
    rw [length,clock,additive]
    exact book
  simpa only [length,clock,additive] using compile_word word xp xo zp zo valid align

theorem band (k : Nat) :
    2048≤N k ∧ 8*N k≤Q k ∧ Q k<9*N k ∧ 25*N k<Y k ∧ 4*Y k<101*N k := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [N]
    exact Nat.le_trans (by decide : 2048≤327011973360042097969616925075523440725119)
      (Nat.le_add_right _ _)
  · simp only [N,Q,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
    exact affine_le (by decide) (by decide) k
  · simp only [N,Q,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
    exact affine_lt (by decide) (by decide) k
  · simp only [N,Y,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
    exact affine_lt (by decide) (by decide) k
  · simp only [N,Y,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
    exact affine_lt (by decide) (by decide) k

theorem phases (k : Nat) : Q k%27=2 ∧ Y k%27=20 ∧ Y k%2=1 := by
  constructor
  · rw [Q,affine_mod (by decide)]
  · constructor
    · rw [Y,affine_mod (by decide)]
    · rw [Y,affine_mod (by decide)]

/-- The two cuts use the same actual seed, via the sealed clock-67 prefix. -/
theorem history (k : Nat) :
    Segment (N k) (Q k) 77 119 costQ ∧ Segment (N k) (Y k) 90 138 costY := by
  have prior := (pivotHistory (parameter k)).2.2.2.2
  rw [seed_eq] at prior
  have xp : 0<X (parameter k) := by
    rw [cut_affine]
    exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)
  have xo : X (parameter k)%2=1 := by
    rw [cut_affine,affine_mod (by decide)]
  have qp : 0<Q k := by
    rw [Q]
    exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)
  have qo : Q k%2=1 := by rw [Q,affine_mod (by decide)]
  have yp : 0<Y k := by
    rw [Y]
    exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)
  have qBook : (2:Nat)^13*Q k=3^10*X (parameter k)+66793 := by
    rw [Q,cut_affine]
    exact affine_book (by decide) (by decide) k
  have yBook : (2:Nat)^32*Y k=3^23*X (parameter k)+177814042379 := by
    rw [Y,cut_affine]
    exact affine_book (by decide) (by decide) k
  have qPath := word_segment wordQ xp xo qp qo (by simp [wordQ,ValWord])
    (by decide) (by decide) (by decide) qBook
  have yPath := word_segment wordY xp xo yp (phases k).2.2 (by simp [wordY,wordQ,ValWord])
    (by decide) (by decide) (by decide) yBook
  constructor
  · have eq : 3^10*B67+2^106*66793=costQ := by decide
    simpa only [Nat.reduceAdd,eq] using compose prior qPath
  · have eq : 3^23*B67+2^106*177814042379=costY := by decide
    simpa only [Nat.reduceAdd,eq] using compose prior yPath

/-- The selected cylinder has exactly the four physical valuations
(4,1,1,5) after return 90, preserving its local book and absolute cost. -/
theorem descent_4115 (h : Nat) :
    Segment (Y (2048*h)) (Z h) 4 11 331 ∧
    Segment (N (2048*h)) (Z h) 94 149 costZ ∧ Z h<N (2048*h) := by
  have yp : 0<Y (2048*h) := by
    rw [Y]
    exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)
  have zp : 0<Z h := by
    rw [Z]
    exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)
  have zo : Z h%2=1 := by rw [Z,affine_mod (by decide)]
  have eq : 2^11*Z h=3^4*Y (2048*h)+331 := by
    simp only [Z,Y,←Nat.mul_assoc,Nat.reduceMul]
    exact affine_book (by decide) (by decide) h
  have tail := word_segment [4,1,1,5] yp (phases (2048*h)).2.2 zp zo
    (by simp [ValWord]) (by decide) (by decide) (by decide) eq
  refine ⟨tail,?_,?_⟩
  · have price : 3^4*costY+2^138*331=costZ := by decide
    simpa only [Nat.reduceAdd,price] using compose (history (2048*h)).2 tail
  · simp only [Z,N,←Nat.mul_assoc,Nat.reduceMul]
    exact affine_lt (by decide) (by decide) h

theorem paid_4115 (h : Nat) : A2CertifiedLanding.Descended (N (2048*h)) := by
  obtain ⟨tail,whole,lower⟩ := descent_4115 h
  have point := A2Header.physical_endpoint tail.physical
  have eq : step (orbit (Y (2048*h)) 3)=Z h := by
    rw [←point,show (4 : Nat)=3+1 by decide,orbit_add]
    rfl
  exact ⟨Z h,94,149,costZ,eq ▸ step_pos _,eq ▸ step_odd _,lower,whole⟩

/-- Every eighth historical parameter activates the first-valuation
consumer at the actual cut Y. -/
theorem first_at_least_four (h : Nat) :
    ∃ a, 4≤a ∧ Segment (Y (8*h)) (step (Y (8*h))) 1 a 1 := by
  let V := Y (8*h)
  have phase : V%16=5 := by dsimp only [V,Y]; rw [←Nat.mul_assoc,affine_mod (by decide)]
  have odd := (phases (8*h)).2.2
  have positive : 0<V := by change V%2=1 at odd; omega
  obtain ⟨a,live,factor⟩ := P5R3S5.actual_step_factor V odd
  have zOdd := step_odd V
  have strong : 4≤a := by
    by_cases weak : a<4
    · rcases (show a=1 ∨ a=2 ∨ a=3 by omega) with one|two|three
      · rw [one,Nat.pow_one] at factor
        omega
      · simp only [two,Nat.reducePow] at factor
        omega
      · simp only [three,Nat.reducePow] at factor
        omega
    · omega
  exact ⟨a,strong,P5R3S5.step_segment V a positive odd live factor⟩

def DoseCut (h : Nat) : Nat := 8147434984320388704018155090216032237900643719+
  12725370882271884716949657525077068461780432642*h

/-- This historical subclass performs six actual consecutive doses. -/
theorem six_twos (h : Nat) :
    Segment (Y (2622+4096*h)) (DoseCut h) 6 12 3367 := by
  have yp : 0<Y (2622+4096*h) := by
    rw [Y]
    exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)
  have vp : 0<DoseCut h := by
    rw [DoseCut]
    exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)
  have vo : DoseCut h%2=1 := by rw [DoseCut,affine_mod (by decide)]
  have eq : 2^12*DoseCut h=3^6*Y (2622+4096*h)+3367 := by
    simp only [DoseCut,Y,Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]
    have book : 2^12*(8147434984320388704018155090216032237900643719+
        12725370882271884716949657525077068461780432642*h)=
      3^6*(8191004745446370118465320675987022843267877+
        17455927136175424851782794958953454680082898*(2622+4096*h))+3367 := by
      have a : Y (2622+4096*h)=
          (8191004745446370118465320675987022843267877+
             17455927136175424851782794958953454680082898*2622)+
          (17455927136175424851782794958953454680082898*4096)*h := by
        simp only [Y,Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc]
      change 2^12*DoseCut h=3^6*Y (2622+4096*h)+3367
      rw [a,DoseCut]
      exact affine_book (by decide) (by decide) h
    simpa only [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]
      using book
  exact word_segment [2,2,2,2,2,2] yp (phases (2622+4096*h)).2.2 vp vo
    (by simp [ValWord]) (by decide) (by decide) (by decide) eq

def source (k : Nat) : Nat := 213066830750827693982332174267406172623743+
  454068723960870676427007621754009490230272*k

private def sourcePrefix : List Nat := [1,1,1,1,1,1,3,1,2,1]

/-- A separate mixed source when the first valuation from the historical
Y is six. Its subsequent valuation is the real b, not an extra guard. -/
theorem capture_next_six {k R T b : Nat} (six : Segment (Y k) R 1 6 1)
    (last : Segment R T 1 b 1) (live : 1≤b) :
    0<source k ∧ source k%2=1 ∧ source k<N k ∧
      Segment (N k) T 92 (144+b) 726834265024151308109425250409463233613629361 ∧
      Segment (source k) T 11 (15+b) 210299 := by
  have wp : 0<source k := by
    rw [source]
    exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)
  have wo : source k%2=1 := by rw [source,affine_mod (by decide)]
  have lower : source k<N k := affine_lt (by decide) (by decide) k
  have tp : 0<T := A2Header.physical_endpoint last.physical ▸ step_pos R
  have to : T%2=1 := A2Header.physical_endpoint last.physical ▸ step_odd R
  have start : 512*Y k=3^9*source k+19555 := by
    rw [Y,source]
    exact affine_book (by decide) (by decide) k
  have tail : Segment (Y k) T 2 (6+b) 67 := by
    simpa only [Nat.pow_one,Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] using compose six last
  have endBook : 2^(6+b)*T=9*Y k+67 := by
    simpa only [Nat.reducePow] using tail.book
  have endSource : 2^(15+b)*T=3^11*source k+210299 := calc
    _ = 512*(2^(6+b)*T) := by
      rw [show (15+b)=9+(6+b) by omega,Nat.pow_add,Nat.mul_assoc]
    _ = 512*(9*Y k+67) := by rw [endBook]
    _ = 9*(512*Y k)+512*67 := by rw [Nat.mul_add]; ac_rfl
    _ = _ := by
      rw [start,Nat.mul_add,←Nat.mul_assoc]
  have long : (sourcePrefix++[b+2]).length=11 := rfl
  have clock : total (sourcePrefix++[b+2])=15+b := by
    rw [total_snoc]
    change 13+(b+2)=15+b
    omega
  have additive : cost (sourcePrefix++[b+2])=210299 := by
    rw [cost_snoc]
    decide
  have valid : ValWord (sourcePrefix++[b+2]) := by
    simp [ValWord,sourcePrefix,Nat.le_trans live (Nat.le_add_right b 2)]
  refine ⟨wp,wo,lower,?_,word_segment _ wp wo tp to valid long clock additive endSource⟩
  have bc : 3^2*costY+2^138*67=726834265024151308109425250409463233613629361 := by decide
  simpa only [Nat.reduceAdd,←Nat.add_assoc,bc] using compose (history k).2 tail

end CollatzCharacterBridge.Q81R5Historical
