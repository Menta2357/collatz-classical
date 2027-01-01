import Q81HardActivation

namespace CollatzCharacterBridge.Q81PureHighThree

open StagedCylinder (Segment compose)
open Front4bQ81C7Next (X pivotHistory)
open Front4bRowC7 (seed)
open A2FirstCrossingFusion (Paid)
open A2CertifiedLanding (PaidMeeting)
open Q81HardOrbit (cut)

set_option maxHeartbeats 850000
set_option maxRecDepth 15000

def Band (N z : Nat) : Prop := 6*N≤z ∧ z<9*N

/-- A pure high excursion begins with a real three and then reaches the next
high cut using two or three real ones. Both endpoints retain the same N. -/
def Hop (N y z : Nat) : Prop :=
  Band N y ∧ Band N z ∧ ∃ q, Segment y q 1 3 1 ∧
    (Segment q z 2 2 5 ∨ Segment q z 3 3 19)

theorem hop_book {N y z : Nat} (hop : Hop N y z) :
    Segment y z 3 5 49 ∨ Segment y z 4 6 179 := by
  obtain ⟨_,_,q,first,last|last⟩ := hop
  · exact Or.inl (compose first last)
  · exact Or.inr (compose first last)

theorem residue {N y z : Nat} (hop : Hop N y z) : z%27=26 := by
  rcases hop_book hop with h|h
  · have eq : 32*z=27*y+49 := h.book
    omega
  · have eq : 64*z=81*y+179 := h.book
    omega

/-- The two incoming words cannot compete at the same endpoint in [6N,9N). -/
theorem predecessor_unique {N x y z : Nat} (first : Hop N x z) (second : Hop N y z) : x=y := by
  obtain ⟨xlo,xhi⟩ := first.1
  obtain ⟨ylo,yhi⟩ := second.1
  rcases hop_book first with f|f <;> rcases hop_book second with s|s
  · have fEq : 32*z=27*x+49 := f.book
    have sEq : 32*z=27*y+49 := s.book
    omega
  · have fEq : 32*z=27*x+49 := f.book
    have sEq : 64*z=81*y+179 := s.book
    omega
  · have fEq : 64*z=81*x+179 := f.book
    have sEq : 32*z=27*y+49 := s.book
    omega
  · have fEq : 64*z=81*x+179 := f.book
    have sEq : 64*z=81*y+179 := s.book
    omega

private theorem collision (n : Nat) (f : Nat→Nat) (fit : ∀ i≤n, f i<n) :
    ∃ i j, i<j ∧ j≤n ∧ f i=f j := by
  induction n generalizing f with
  | zero => have no := fit 0 (by decide); omega
  | succ n ih =>
    by_cases repetition : ∃ j, 1≤j ∧ j≤n+1 ∧ f 0=f j
    · obtain ⟨j,hj,bnd,e⟩ := repetition
      exact ⟨0,j,by omega,bnd,e⟩
    let g (i : Nat) := if f (i+1)<f 0 then f (i+1) else f (i+1)-1
    have exclude (i : Nat) (hi : i≤n) : f (i+1)≠f 0 := by
      intro eq
      exact repetition ⟨i+1,by omega,by omega,eq.symm⟩
    have place (i : Nat) (hi : i≤n) : g i<n := by
      have a := fit (i+1) (by omega)
      have b := fit 0 (by omega)
      have ne := exclude i hi
      dsimp only [g]
      split <;> omega
    obtain ⟨i,j,lt,bnd,e⟩ := ih g place
    have ei := exclude i (by omega)
    have ej := exclude j bnd
    dsimp only [g] at e
    split at e <;> split at e <;> exact ⟨i+1,j+1,by omega,by omega,by omega⟩

private theorem repeat_back {N limit : Nat} {Y : Nat→Nat}
    (walk : ∀ i<limit, Hop N (Y i) (Y (i+1))) :
    ∀ i j, i<j → j≤limit → Y i=Y j → ∃ k, 0<k ∧ k≤limit ∧ Y k=Y 0 := by
  intro i
  induction i with
  | zero => intro j h bound eq; exact ⟨j,h,bound,eq.symm⟩
  | succ i ih =>
    intro j lt bound eq
    cases j with
    | zero => omega
    | succ j =>
      have left := walk i (by omega)
      rw [eq] at left
      exact ih j (by omega) (by omega) (predecessor_unique left (walk j (by omega)))

/-- There are at most 3N possible values in the band, so 3N physical hops
already force a positive return to the first cut. -/
theorem finite_return_to_start {N : Nat} {Y : Nat→Nat} (initial : Band N (Y 0))
    (walk : ∀ i<3*N, Hop N (Y i) (Y (i+1))) :
    ∃ k, 0<k ∧ k≤3*N ∧ Y k=Y 0 := by
  have inside (i : Nat) (bound : i≤3*N) : Band N (Y i) := by
    cases i with
    | zero => exact initial
    | succ i => exact (walk i (by omega)).2.1
  let f (i : Nat) := Y i-6*N
  have fit (i : Nat) (bound : i≤3*N) : f i<3*N := by
    have cap := (inside i bound).2
    dsimp only [f]
    omega
  obtain ⟨i,j,lt,bound,same⟩ := collision (3*N) f fit
  have iLo := (inside i (by omega)).1
  have jLo := (inside j bound).1
  have equal : Y i=Y j := by dsimp only [f] at same; omega
  exact repeat_back walk i j lt bound equal

theorem return_to_start {N : Nat} {Y : Nat→Nat}
    (walk : ∀ i, Hop N (Y i) (Y (i+1))) : ∃ k, 0<k ∧ Y k=Y 0 := by
  obtain ⟨k,positive,_,eq⟩ := finite_return_to_start (walk 0).1 (fun i _ => walk i)
  exact ⟨k,positive,eq⟩

/-- A pure sequence through the finite horizon gives two typed
predecessors to its first cut. -/
theorem finite_two_incoming {N : Nat} {Y : Nat→Nat} (initial : Band N (Y 0))
    (walk : ∀ i<3*N, Hop N (Y i) (Y (i+1))) :
    ∃ p q, Hop N p q ∧ Hop N q (Y 0) := by
  obtain ⟨k,positive,bound,eq⟩ := finite_return_to_start initial walk
  cases k with
  | zero => omega
  | succ k =>
    have last := walk k (by omega)
    rw [eq] at last
    cases k with
    | zero => exact ⟨Y 0,Y 0,last,last⟩
    | succ k => exact ⟨Y k,Y (k+1),walk k (by omega),last⟩

theorem two_incoming {N : Nat} {Y : Nat→Nat}
    (walk : ∀ i, Hop N (Y i) (Y (i+1))) :
    ∃ p q, Hop N p q ∧ Hop N q (Y 0) :=
  finite_two_incoming (walk 0).1 (fun i _ => walk i)

theorem no_chain_of_initial_phase {N : Nat} {Y : Nat→Nat} (phase : Y 0%27≠26)
    (walk : ∀ i, Hop N (Y i) (Y (i+1))) : False := by
  obtain ⟨_,_,_,last⟩ := two_incoming walk
  exact phase (residue last)

private def Before (t k : Nat) : Prop :=
  ∀ i<k, X t≤cut t i ∧ cut t i<6*seed t

private theorem scale {p q a s : Nat} (e : Segment p q 1 a 1) (bound : s≤a) :
    2^s*q≤3*p+1 :=
  e.book ▸ Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) bound)

private theorem small_before {t k i : Nat} (before : Before t k)
    (hi : 6*seed t≤cut t k) (inside : i<k) :
    Q81HardMacroGraph.SmallEdge (cut t i) (cut t (i+1)) := by
  obtain ⟨a,pos,edge⟩ := Q81HardOrbit.raw_edge t i
  have yLo : X t≤cut t (i+1) := by
    by_cases earlier : i+1<k
    · exact (before (i+1) earlier).1
    have cap := (pivotHistory t).2.2.1
    rw [show i+1=k by omega]
    omega
  have xHi := (before i inside).2
  have pivot := Q81HardOrbit.pivot_large t
  have aSmall : a≤3 := by
    by_cases aval : 4≤a
    · have fence : 16*cut t (i+1)≤3*cut t i+1 := scale edge aval
      omega
    · omega
  have book := edge.book
  have cases : a=1 ∨ a=2 ∨ a=3 := by omega
  rcases cases with eq|eq|eq
  · rw [eq] at book
    exact Or.inl book
  · rw [eq] at book
    exact Or.inr (Or.inl book)
  · rw [eq] at book
    exact Or.inr (Or.inr book)

private theorem nonzero_phase {t k i : Nat} (before : Before t k)
    (hi : 6*seed t≤cut t k) (inside : i≤k) : cut t i%3≠0 := by
  cases i with
  | zero =>
    change X t%3≠0
    rw [Front4bQ81C7Next.xAffine t]
    omega
  | succ i =>
    rcases small_before before hi (by omega : i<k) with one|two|three <;> omega

private theorem make {t i a : Nat} (positive : 0<a)
    (book : 2^a*cut t (i+1)=3*cut t i+1) : Segment (cut t i) (cut t (i+1)) 1 a 1 :=
  ⟨A2Header.Physical.edge (Q81HardOrbit.cut_positive t i) (Q81HardOrbit.cut_odd t i)
    (Q81HardOrbit.cut_positive t (i+1)) (Q81HardOrbit.cut_odd t (i+1)) positive book.symm,book⟩

private theorem one_before_eight {t k i : Nat} (prior : Before t k)
    (hi : 6*seed t≤cut t k) (inside : i<k) (phase : cut t (i+1)%9=8) :
    Segment (cut t i) (cut t (i+1)) 1 1 1 := by
  have nz := nonzero_phase prior hi (by omega : i≤k)
  have f : 2*cut t (i+1)=3*cut t i+1 := by
    rcases small_before prior hi inside with one|two|three <;> omega
  exact make (by decide) f

/-- If a candidate earlier valuation three starts outside the original
protected interval, its low historical competitor must instead be a one. -/
private theorem actual_one {t k i Y : Nat} (prior : Before t k)
    (hi : 6*seed t≤cut t k) (inside : i<k) (yHigh : 6*seed t≤Y)
    (remote : Segment Y (cut t (i+1)) 1 3 1) :
    Segment (cut t i) (cut t (i+1)) 1 1 1 := by
  have virtualBook : 8*cut t (i+1)=3*Y+1 := remote.book
  have sourceBound := (prior i inside).2
  have actualBook : 2*cut t (i+1)=3*cut t i+1 := by
    rcases small_before prior hi inside with one|two|three <;> omega
  exact make (by decide) actualBook

private theorem growBound (t k : Nat) : 2^k*(cut t k+1)≤3^k*(X t+1) := by
  induction k with
  | zero => simp [cut,orbit]
  | succ k ih =>
    obtain ⟨a,live,e⟩ := Q81HardOrbit.raw_edge t k
    have step : 2*cut t (k+1)≤3*cut t k+1 := scale e live
    rw [Nat.pow_succ,Nat.pow_succ]
    calc
      _ = 2^k*(2*(cut t (k+1)+1)) := by ac_rfl
      _ ≤ 2^k*(3*(cut t k+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 3*(2^k*(cut t k+1)) := by ac_rfl
      _ ≤ 3*(3^k*(X t+1)) := Nat.mul_le_mul_left _ ih
      _ = (3^k*3)*(X t+1) := by ac_rfl

private theorem high_index {t k : Nat} (height : 6*seed t≤cut t k) : 5≤k := by
  by_cases enough : 5≤k
  · exact enough
  have low := growBound t k
  have cap := (pivotHistory t).2.2.1
  have big := (pivotHistory t).1
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases cases with eq|eq|eq|eq|eq <;> rw [eq] at low height <;>
    simp only [Nat.reducePow,Nat.one_mul] at low <;> omega

private theorem lower_high_index {t k : Nat} (height : 8*seed t≤3*cut t k) : 3≤k := by
  by_cases enough : 3≤k
  · exact enough
  have low := growBound t k
  have cap := (pivotHistory t).2.2.1
  have big := (pivotHistory t).1
  have cases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases cases with eq|eq|eq <;> rw [eq] at low height <;>
    simp only [Nat.reducePow,Nat.one_mul] at low <;> omega

private theorem later_bits {p q a : Nat} (last : Segment p q 1 a 1) :
    0<q ∧ q%2=1 := by
  rw [←A2Header.physical_endpoint last.physical]
  exact ⟨step_pos _,step_odd _⟩

private theorem pay_73 {N w q j S C : Nat} (history : Segment N q j S C)
    (wp : 0<w) (wo : w%2=1) (price : w<N) (qp : 0<q) (qo : q%2=1)
    (source : 32*q=81*w+73) : Paid (N) := by
  have aux : Segment w q 4 5 73 :=
    A2SecondSwitchWordCompiler.compile_word [1,1,2,1] wp wo qp qo
      (by simp [A2SecondSwitchWordCompiler.ValWord]) source
  exact Or.inr ⟨w,q,_,_,_,_,_,_,wp,wo,price,qp,qo,history,aux⟩

private theorem pay_227 {N w q j S C : Nat} (history : Segment N q j S C)
    (wp : 0<w) (wo : w%2=1) (price : w<N) (qp : 0<q) (qo : q%2=1)
    (source : 64*q=243*w+227) : Paid (N) := by
  have aux : Segment w q 5 6 227 :=
    A2SecondSwitchWordCompiler.compile_word [1,1,1,2,1] wp wo qp qo
      (by simp [A2SecondSwitchWordCompiler.ValWord]) source
  exact Or.inr ⟨w,q,_,_,_,_,_,_,wp,wo,price,qp,qo,history,aux⟩

set_option maxHeartbeats 1500000 in
private theorem paid_after_three_ones {N V H Q j S C : Nat}
    (origin : Segment N V j S C) (ones : Segment V H 3 3 19)
    (follow : Segment H Q 1 3 1) (height : H<9*N)
    (payable : V<2*N+1 ∨ V%3=2) : Paid N := by
  have tail : Segment V Q 4 6 65 := compose ones follow
  have law : 64*Q=81*V+65 := tail.book
  have onesLaw : 8*H=27*V+19 := ones.book
  have full := compose origin tail
  obtain ⟨qp,qo⟩ := later_bits follow
  rcases payable with half|phase
  · let w := (V-1)/2
    have restore : 2*w+1=V := by dsimp only [w]; omega
    have eq : 32*Q=81*w+73 := by omega
    have wo : w%2=1 := by omega
    have price : w<N := by omega
    exact pay_73 full (by omega) wo price qp qo eq
  · let w := V/3
    have restore := Nat.mod_add_div V 3
    rw [phase] at restore
    change 2+3*w=V at restore
    have eq : 64*Q=243*w+227 := calc
      _ = 81*V+65 := law
      _ = 81*(2+3*w)+65 := congrArg (fun z : Nat => 81*z+65) restore.symm
      _ = _ := by
        simp only [Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
        omega
    have wo : w%2=1 := by clear phase restore law onesLaw; omega
    have price : w<N := Nat.div_lt_of_lt_mul (by omega : V<3*N)
    have wp : 0<w := Nat.pos_of_ne_zero (by intro zero; rw [zero] at wo; contradiction)
    exact pay_227 (w:=w) full wp wo price qp qo eq

private theorem paid_after_four_ones {N V H Q j S C : Nat}
    (origin : Segment N V j S C) (ones : Segment V H 4 4 65)
    (follow : Segment H Q 1 3 1) (height : H<9*N) : Paid N := by
  have tail : Segment V Q 5 7 211 := compose ones follow
  have law : 128*Q=243*V+211 := tail.book
  have onesLaw : 16*H=81*V+65 := ones.book
  let w := (V-1)/2
  have restore : 2*w+1=V := by dsimp only [w]; omega
  have eq : 64*Q=243*w+227 := by omega
  have wo : w%2=1 := by omega
  have price : w<N := by omega
  obtain ⟨qp,qo⟩ := later_bits follow
  exact pay_227 (compose origin tail) (by omega) wo price qp qo eq

private theorem historyAt (t k : Nat) :
    ∃ S C, Segment (seed t) (cut t k) (67+k) S C := by
  obtain ⟨S,C,pre⟩ := Q81WideActivation.localBook t k
  exact ⟨_,_,compose (pivotHistory t).2.2.2.2 pre⟩

private theorem two_actual_ones {t k j : Nat} (prior : Before t k)
    (hi : 6*seed t≤cut t k) (time : j+2≤k) (phase : cut t (j+2)%27=26) :
    Segment (cut t j) (cut t (j+2)) 2 2 5 := by
  have lastPhase : cut t (j+1+1)%9=8 := by rw [show j+1+1=j+2 by omega]; omega
  have last : Segment (cut t (j+1)) (cut t (j+2)) 1 1 1 :=
    one_before_eight (i:=j+1) prior hi (by omega) lastPhase
  have lastBook : 2*cut t (j+2)=3*cut t (j+1)+1 := last.book
  have head : Segment (cut t j) (cut t (j+1)) 1 1 1 :=
    one_before_eight prior hi (by omega : j<k) (by omega)
  exact compose head last

private theorem three_actual_ones {t k j : Nat} (prior : Before t k)
    (hi : 6*seed t≤cut t k) (time : j+3≤k) (phase : cut t (j+3)%81=80) :
    Segment (cut t j) (cut t (j+3)) 3 3 19 := by
  have lastPhase : cut t (j+1+2)%27=26 := by rw [show j+1+2=j+3 by omega]; omega
  have last : Segment (cut t (j+1)) (cut t (j+3)) 2 2 5 :=
    two_actual_ones (j:=j+1) prior hi (by omega) lastPhase
  have lastBook : 4*cut t (j+3)=9*cut t (j+1)+5 := last.book
  have head : Segment (cut t j) (cut t (j+1)) 1 1 1 :=
    one_before_eight prior hi (by omega : j<k) (by omega)
  exact compose head last

private theorem earlier_quarter_for_phase {t k j : Nat} (prior : Before t k)
    (hi : 6*seed t≤cut t k) (earlier : j<k) (upper : cut t j<3*seed t)
    (large : 8*seed t≤3*cut t j) (phase : cut t j%27=26) : Paid (seed t) := by
  have jLarge := lower_high_index large
  let l := j-3
  have lj : l+3=j := by dsimp only [l]; omega
  rw [←lj] at upper phase
  have ones : Segment (cut t (l+1)) (cut t (l+3)) 2 2 5 :=
    two_actual_ones prior hi (by omega) phase
  have book : 4*cut t (l+3)=9*cut t (l+1)+5 := ones.book
  have raw := small_before prior hi (by omega : l<k)
  have prev := (prior l (by omega)).1
  have xLo := (pivotHistory t).2.1
  rcases raw with one|two|three
  · omega
  · omega
  · obtain ⟨S,C,past⟩ := historyAt t l
    have last : Segment (cut t l) (cut t (l+1)) 1 3 1 := make (by decide) three
    exact Or.inr (Q81HighConsumers.pay_quarter past last (by decide) (by omega))

private theorem incoming_three_pays {t j Y R Q : Nat} (prior : Before t (j+4))
    (hi : 6*seed t≤cut t (j+4)) (cap : cut t (j+4)<9*seed t) (yHigh : 6*seed t≤Y)
    (virtual : Segment Y R 1 3 1) (hypo : Segment R (cut t (j+4)) 3 3 19)
    (next : Segment (cut t (j+4)) Q 1 3 1) : Paid (seed t) := by
  have hBook : 64*cut t (j+4)=81*Y+179 :=
    (show Segment Y (cut t (j+4)) 4 6 179 from compose virtual hypo).book
  have onesPhase : cut t (j+1+3)%81=80 := by rw [show j+1+3=j+4 by omega]; omega
  have ones : Segment (cut t (j+1)) (cut t (j+4)) 3 3 19 :=
    three_actual_ones (j:=j+1) prior hi (by omega) onesPhase
  have real : 8*cut t (j+4)=27*cut t (j+1)+19 := ones.book
  have aux : 8*cut t (j+4)=27*R+19 := hypo.book
  have equal : R=cut t (j+1) := by omega
  rw [equal] at virtual
  have fourth := actual_one prior hi (by omega : j<j+4) yHigh virtual
  have four : Segment (cut t j) (cut t (j+4)) 4 4 65 := compose fourth ones
  obtain ⟨S,C,past⟩ := historyAt t j
  exact paid_after_four_ones past four next cap

private theorem incoming_two_pays {t j P Y R Q : Nat} (prior : Before t (j+4))
    (hi : 6*seed t≤cut t (j+4)) (cap : cut t (j+4)<9*seed t)
    (beforeCycle : Hop (seed t) P Y)
    (virtual : Segment Y R 1 3 1) (hypo : Segment R (cut t (j+4)) 2 2 5)
    (next : Segment (cut t (j+4)) Q 1 3 1) : Paid (seed t) := by
  have hBook : 32*cut t (j+4)=27*Y+49 :=
    (show Segment Y (cut t (j+4)) 3 5 49 from compose virtual hypo).book
  have onesPhase : cut t (j+2+2)%27=26 := by rw [show j+2+2=j+4 by omega]; omega
  have ones : Segment (cut t (j+2)) (cut t (j+4)) 2 2 5 :=
    two_actual_ones (j:=j+2) prior hi (by omega) onesPhase
  have real : 4*cut t (j+4)=9*cut t (j+2)+5 := ones.book
  have aux : 4*cut t (j+4)=9*R+5 := hypo.book
  have equal : R=cut t (j+2) := by omega
  rw [equal] at virtual
  have ylo := beforeCycle.2.1.1
  have yhi := beforeCycle.2.1.2
  have pHi := beforeCycle.1.2
  have third := actual_one prior hi (by omega : j+1<j+4) ylo virtual
  have three : Segment (cut t (j+1)) (cut t (j+4)) 3 3 19 := compose third ones
  obtain ⟨S,C,past⟩ := historyAt t (j+1)
  by_cases payable : cut t (j+1)<2*seed t+1 ∨ cut t (j+1)%3=2
  · exact paid_after_three_ones past three next cap payable
  have largeV : 2*seed t+1≤cut t (j+1) := by omega
  have vPhase : cut t (j+1)%3=1 := by
    have nz := nonzero_phase prior hi (by omega : j+1≤j+4)
    omega
  have dose : 4*cut t (j+1)=3*cut t j+1 := by
    rcases small_before prior hi (by omega : j<j+4) with one|two|three <;> omega
  have qEq : 8*cut t (j+2)=3*Y+1 := virtual.book
  have vEq : 2*cut t (j+2)=3*cut t (j+1)+1 := third.book
  have yEq : Y=3*cut t j+2 := by omega
  have uHi : cut t j<3*seed t := by omega
  have uLo : 8*seed t≤3*cut t j := by omega
  have uPhase : cut t j%27=26 := by
    rcases hop_book beforeCycle with two|three
    · have eq : 32*Y=27*P+49 := two.book
      have nLarge := (pivotHistory t).1
      omega
    · have eq : 64*Y=81*P+179 := three.book
      omega
  exact earlier_quarter_for_phase prior hi (by omega) uHi uLo uPhase

/-- The finite horizon for a pure valuation-three exchange after the
actual first 6N overflow. -/
theorem first_pure_pays_bounded {t k : Nat} {Y : Nat→Nat}
    (prior : ∀ i<k, X t≤cut t i ∧ cut t i<6*seed t) (high : Band (seed t) (cut t k))
    (first : Y 0=cut t k) (walk : ∀ i<3*seed t, Hop (seed t) (Y i) (Y (i+1))) :
    Paid (seed t) := by
  have large := (pivotHistory t).1
  have firstBand : Band (seed t) (Y 0) := first.symm ▸ high
  obtain ⟨hi,cap⟩ := high
  have ix := high_index hi
  let j := k-4
  have jk : j+4=k := by dsimp only [j]; omega
  obtain ⟨_,_,Q,next,_⟩ := walk 0 (by omega)
  rw [first,←jk] at next
  obtain ⟨P,H,previous,last⟩ := finite_two_incoming firstBand walk
  rw [first,←jk] at last
  rw [←jk] at prior hi cap
  obtain ⟨yBand,_,R,virtual,ones|ones⟩ := last
  · exact incoming_two_pays prior hi cap previous virtual ones next
  · exact incoming_three_pays prior hi cap yBand.1 virtual ones next

theorem first_pure_pays {t k : Nat} {Y : Nat→Nat}
    (prior : ∀ i<k, X t≤cut t i ∧ cut t i<6*seed t) (high : Band (seed t) (cut t k))
    (first : Y 0=cut t k) (walk : ∀ i, Hop (seed t) (Y i) (Y (i+1))) : Paid (seed t) :=
  first_pure_pays_bounded prior high first (fun i _ => walk i)

end CollatzCharacterBridge.Q81PureHighThree
