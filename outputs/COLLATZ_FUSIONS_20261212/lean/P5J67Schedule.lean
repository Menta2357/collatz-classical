import P5J67Crossing

namespace P5J67Schedule

open P5J67Crossing TerrasClock

set_option exponentiation.threshold 1024

abbrev entryTime (m : Nat) := 46+3*m
abbrev exitTime (m r : Nat) := 48+3*m+r
abbrev totalTime (m r a : Nat) := exitTime m r+a
abbrev totalOdds (m r : Nat) := 31+2*m+r

def reference (m : Nat) : Nat :=
  if m=75 then seed89 0 else if m=76 then seed90 0 else seed91 0

/-- Physical shortcut parities of the J67 word. Its fixed part ends after
the first 2, the middle is r+1 odds then one even, and the final edge is
one odd followed by a-1 evens before the next odd endpoint. -/
structure PhysicalWord (N m r a : Nat) : Prop where
  positive : 1≤a
  priorParity : ∀ i<entryTime m, orbit N i%2=orbit (reference m) i%2
  middle : ∀ i≤r, orbit N (entryTime m+i)%2=1
  separator : orbit N (entryTime m+r+1)%2=0
  lastOdd : orbit N (exitTime m r)%2=1
  strip : ∀ i<a-1, orbit N (exitTime m r+1+i)%2=0
  terminal : orbit N (totalTime m r a)%2=1

private theorem parityBooks {N M P : Nat}
    (same : ∀ i<P, orbit N i%2=orbit M i%2) :
    ∀ i≤P, oddCount N i=oddCount M i ∧ oddRuns N i=oddRuns M i := by
  intro i hi
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨count,runs⟩ := ih (by omega)
    have actual := same i (by omega)
    have prior := same (i-1) (by omega)
    exact ⟨by simp only [oddCount,actual,count],by simp only [oddRuns_succ,actual,prior,runs]⟩

set_option maxRecDepth 8192 in
private theorem referenceData (m : Nat) (sizes : m=75 ∨ m=76 ∨ m=77) :
    oddCount (reference m) (entryTime m)=29+2*m ∧
    oddRuns (reference m) (entryTime m)=m+12 ∧
    orbit (reference m) (entryTime m-1)%2=0 ∧
    2^(entryTime m+2)≤3^(30+2*m) ∧
    ∀ t≤entryTime m, 2^t≤3^(oddCount (reference m) t) := by
  rcases sizes with rfl | rfl | rfl
  · exact ⟨by decide,by decide,by decide,by decide,
      fun t ht => (crossing89 0).1.2 t (by change t≤271 at ht; omega)⟩
  · exact ⟨by decide,by decide,by decide,by decide,
      fun t ht => (crossing90 0).1.2 t (by change t≤274 at ht; omega)⟩
  · exact ⟨by decide,by decide,by decide,by decide,
      fun t ht => (crossing91 0).1.2 t (by change t≤277 at ht; omega)⟩

private theorem oddBurst {N p : Nat} (pre : orbit N (p-1)%2=0) {ℓ : Nat}
    (odd : ∀ i<ℓ, orbit N (p+i)%2=1) :
    oddCount N (p+ℓ)=oddCount N p+ℓ ∧
      oddRuns N (p+ℓ)=oddRuns N p+(if ℓ=0 then 0 else 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    obtain ⟨count,runs⟩ := ih (fun i hi => odd i (by omega))
    have bit := odd ℓ (by omega)
    constructor
    · change oddCount N (p+ℓ+1)=oddCount N p+ℓ+1
      rw [oddCount,if_pos bit,count]
    · rw [Nat.add_succ,oddRuns_succ,bit,runs]
      cases ℓ with
      | zero => simp [pre]
      | succ i =>
        have before := odd i (by omega)
        have time : (p+(i+1)-1)=p+i := by omega
        have positive : p+(i+1)≠0 := by omega
        simp [time,before,positive]

private theorem evenAdvance (N p ℓ : Nat) (even : ∀ i<ℓ, orbit N (p+i)%2=0) :
    oddCount N (p+ℓ)=oddCount N p ∧ oddRuns N (p+ℓ)=oddRuns N p ∧
    additive N (p+ℓ)=additive N p := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    obtain ⟨count,runs,book⟩ := ih (fun i hi => even i (by omega))
    have no : ¬orbit N (p+ℓ)%2=1 := by rw [even ℓ (by omega)]; decide
    rw [Nat.add_succ]
    simp only [oddCount,no,if_neg,Nat.add_zero,oddRuns_succ,false_and,if_false,additive,
      true_and,
      count,runs,book]

private theorem growPrice {x y : Nat} (bound : 2^x≤3^y) (r : Nat) :
    2^(x+r)≤3^(y+r) := by
  rw [Nat.pow_add,Nat.pow_add]
  exact Nat.mul_le_mul bound (Nat.pow_le_pow_left (by decide : 2≤3) r)

private theorem priorAndOddStart {N m r a : Nat} (sizes : m=75 ∨ m=76 ∨ m=77)
    (word : PhysicalWord N m r a) :
    (∀ t≤exitTime m r, 2^t≤3^(oddCount N t)) ∧
    oddCount N (exitTime m r+1)=totalOdds m r ∧
    oddRuns N (exitTime m r+1)=m+14 := by
  let p := entryTime m
  have ⟨refCount,refRuns,refEven,refPrice,refSafe⟩ := referenceData m sizes
  have same := parityBooks word.priorParity
  have ⟨countP,runsP⟩ := same p (Nat.le_refl _)
  rw [refCount] at countP
  rw [refRuns] at runsP
  have previous : orbit N (p-1)%2=0 := by
    rw [word.priorParity (p-1) (by dsimp [p,entryTime]; omega)]
    exact refEven
  have middle : ∀ i<r+1, orbit N (p+i)%2=1 :=
    fun i hi => word.middle i (by omega)
  have ⟨middleCount,middleRuns⟩ := oddBurst previous middle
  have beforeLast : exitTime m r-1=p+r+1 := by dsimp [p,exitTime,entryTime]; omega
  have endMiddle : exitTime m r=(p+(r+1))+1 := by dsimp [p,exitTime,entryTime]; omega
  have noSep : ¬orbit N (p+(r+1))%2=1 := by
    rw [show p+(r+1)=entryTime m+r+1 by dsimp [p]; omega,word.separator]
    decide
  have atExitCount : oddCount N (exitTime m r)=30+2*m+r := by
    rw [endMiddle,oddCount,if_neg noSep,Nat.add_zero,middleCount,countP]
    omega
  have atExitRuns : oddRuns N (exitTime m r)=m+13 := by
    rw [endMiddle,oddRuns_succ]
    simp only [noSep,false_and,if_false,Nat.add_zero,middleRuns,runsP]
    rw [if_neg (Nat.succ_ne_zero r)]
  refine ⟨?_,?_,?_⟩
  · intro t ht
    by_cases inPrefix : t≤p
    · rw [(same t inPrefix).1]
      exact refSafe t inPrefix
    · by_cases atExit : t=exitTime m r
      · subst t
        rw [atExitCount,show exitTime m r=(entryTime m+2)+r by dsimp [exitTime,entryTime]; omega]
        exact growPrice refPrice r
      · let ℓ := t-p
        have hℓ : ℓ≤r+1 := by dsimp [ℓ,p,exitTime,entryTime] at *; omega
        have tEq : t=p+ℓ := by dsimp [ℓ]; omega
        have progressed := (oddBurst (ℓ := ℓ) previous (fun i hi => middle i (by omega : i<r+1))).1
        have basePrice : 2^p≤3^(oddCount N p) := by rw [(same p (Nat.le_refl _)).1]; exact refSafe p (Nat.le_refl _)
        rw [tEq,progressed]
        exact growPrice basePrice ℓ
  · rw [oddCount,word.lastOdd,if_pos rfl,atExitCount]
    dsimp [totalOdds]
    omega
  · rw [oddRuns_succ,word.lastOdd,beforeLast,show p+r+1=entryTime m+r+1 by rfl,word.separator,atExitRuns]
    simp

private theorem firstThreshold (x b : Nat) (hit : x<2^b) :
    ∃ t≤b, x<2^t ∧ ∀ s<t, 2^s≤x := by
  induction b with
  | zero => exact ⟨0,by omega,hit,by omega⟩
  | succ b ih =>
    by_cases earlier : x<2^b
    · obtain ⟨t,tb,crossed,prior⟩ := ih earlier
      exact ⟨t,by omega,crossed,prior⟩
    · exact ⟨b+1,by omega,hit,fun s hs =>
        Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : s≤b)) (Nat.le_of_not_gt earlier)⟩

/-- A physical J67 word supplies the exact first shortcut contraction
at 89, 90, or 91 runs for every r and terminal valuation a that pays the
coefficient guard. The two clocks have one and the same additive. -/
theorem firstCrossing {N m r a : Nat} (sizes : m=75 ∨ m=76 ∨ m=77)
    (word : PhysicalWord N m r a) (gate : 3^totalOdds m r<2^totalTime m r a) :
    ∃ t, exitTime m r+1<t ∧ t≤totalTime m r a ∧ FirstContraction N t ∧
      oddRuns N t=m+14 ∧ oddCount N t=totalOdds m r ∧
      additive N t=additive N (totalTime m r a) ∧
      orbit N t=2^(totalTime m r a-t)*orbit N (totalTime m r a) := by
  obtain ⟨before,count,runs⟩ := priorAndOddStart sizes word
  let p := exitTime m r+1
  let S := totalTime m r a
  let d := totalOdds m r
  have startPrice : 2^p≤3^d := by
    have cost := before (exitTime m r) (Nat.le_refl _)
    have next := count
    rw [oddCount,word.lastOdd,if_pos rfl] at next
    dsimp [p,d]
    rw [←next,Nat.pow_succ,Nat.pow_succ]
    exact Nat.mul_le_mul cost (by decide)
  have stripBooks : ∀ u, p≤u → u≤S →
      oddCount N u=d ∧ oddRuns N u=m+14 ∧ additive N u=additive N p := by
    intro u lo hi
    have reindex : p+(u-p)=u := Nat.add_sub_of_le lo
    have h := evenAdvance N p (u-p) (fun i ilt => word.strip i (by
      dsimp [p,S,totalTime] at hi ilt
      omega))
    rw [reindex,count,runs] at h
    exact h
  obtain ⟨t,upper,cross,prior⟩ := firstThreshold (3^d) S gate
  have late : p<t := by
    apply Nat.lt_of_not_ge
    intro h
    exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) h) startPrice)) cross
  have ⟨ct,rt,bt⟩ := stripBooks t (Nat.le_of_lt late) upper
  have ⟨cS,_,bS⟩ := stripBooks S (by omega) (Nat.le_refl _)
  refine ⟨t,late,upper,⟨by rwa [ct],?_⟩,rt,ct,bt.trans bS.symm,?_⟩
  · intro u early
    by_cases earlyBlock : u<p
    · exact before u (by dsimp [p] at earlyBlock; omega)
    · rw [(stripBooks u (by omega) (by omega)).1]
      exact prior u early
  · have tBook := exact_book N t
    have sBook := exact_book N S
    rw [ct,bt] at tBook
    rw [cS,bS] at sBook
    have same := tBook.trans sBook.symm
    have power : 2^S=2^t*2^(S-t) := by rw [←Nat.pow_add,Nat.add_sub_of_le upper]
    rw [power,Nat.mul_assoc] at same
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) same

end P5J67Schedule
