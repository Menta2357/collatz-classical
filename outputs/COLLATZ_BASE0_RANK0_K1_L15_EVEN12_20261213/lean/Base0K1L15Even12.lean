import Base0K1L15Even24

namespace Base0K1L15Even12
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

def Good (q n d t h δ : Nat) : Prop :=
  Base0K1L15.Reserve q n d t ∧ 1≤h ∧ δ%2=1 ∧
  Base0K1L15.e t+1=2^h*δ ∧ Base0K1L15.R h δ%4=1 ∧ Base0K1L15.b h δ%96=12

def Removed (i : Nat) : Prop := ∃ q n d t h δ, i=Base0K1L15.a q ∧ Good q n d t h δ

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
    ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i →
    ¬Base0K1L15Odds.Removed i → ¬Base0K1L15Even24.Removed i → ¬Removed i → Transfer i

theorem eligibleOdd {i : Nat} (ternary : (i+1)%3≠0)
    (reserve : (i+1)%8192≠0)
    (guard : ∀ c, i=4*c+1 → (81*c+25)%32≠0)
    (odd : i%2=1) : Eligible0 i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    omega
  · rintro ⟨m, hm⟩
    omega
  · rintro (⟨c,_,_,eq,_,_⟩ | ⟨c,k,d,eq,book,_⟩)
    · omega
    · have blocked := guard c eq
      rw [Nat.mul_assoc] at book
      omega

theorem source (rem : Remaining0) {i : Nat} (odd : i%2=1)
    (eligible : Eligible0 i) (no15 : i%32≠15) (no45 : i%64≠45)
    (no103 : i%128≠103) (noK1 : ∀ j, i ≠ 3249+3456*j) : Transfer i := by
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer _ direct
  · refine rem i odd eligible no15 direct
      (fun hit => no45 (CollatzResidualBase0Rank0Phase103.excluded_mod64 hit))
      no103 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j,_,eq⟩
      exact noK1 j eq
    · rintro ⟨j,eq⟩
      rw [Base0K1Q0.a_old_index] at eq
      exact noK1 _ eq
    · rintro ⟨j,eq⟩
      rw [Base0K1Q3.a_old_index] at eq
      exact noK1 _ eq
    · rintro ⟨j,eq⟩
      rw [Base0K1Q6.a_old_index] at eq
      exact noK1 _ eq
    · rintro ⟨j,n,d,M,eq,_⟩
      exact noK1 j eq
    · rintro ⟨j,n,d,t,k,u,eq,_⟩
      exact noK1 j eq
    · rintro ⟨j,n,d,t,k,u,eq,_⟩
      exact noK1 j eq
    · rintro ⟨j,n,d,t,k,u,eq,_⟩
      exact noK1 j eq

    · rintro ⟨j,n,d,t,k,u,eq,_⟩
      exact noK1 j eq

private theorem transport {x y m k l ox oy bx by' : Nat} {wx wy : String}
    (left : Path x k m ox bx wx) (right : Path y l m oy by' wy)
    (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [left.1] at reached
  exact (converges_shift y l).mp (by rwa [right.1])

open CollatzResidualBase0Rank0Phase103 in
theorem source103 (rem : Remaining0) (j : Nat) (eligible : Eligible0 (a j)) :
    Transfer (a j) := by
  have hb : Transfer (b j) := by
    refine source rem (by unfold b; omega) (source_eligible eligible)
      (by unfold b; omega) (by unfold b; omega) (by unfold b; omega) ?_
    intro z eq
    unfold b at eq
    omega
  intro hx
  exact transport (bY j) (aY j) (hb (transport (aX j) (bX j) hx))

theorem transfer12 (rem : Remaining0) (j : Nat) (nonzero : j%3≠0) : Transfer (12+96*j) := by
  have p0 : Transfer (9+72*j) := by
    refine source rem (by omega) (eligibleOdd (by omega) (by omega) ?_ (by omega))
      (by omega) (by omega) (by omega) ?_
    · intro c eq
      omega
    · intro k eq
      have h := congrArg (fun u : Nat => u % 216) eq
      omega
  have p1 : Transfer (103+768*j) := by
    rw [show 103+768*j=CollatzResidualBase0Rank0Phase103.a (6*j) by
      unfold CollatzResidualBase0Rank0Phase103.a; omega]
    apply source103 rem
    unfold CollatzResidualBase0Rank0Phase103.a
    exact eligibleOdd (by omega) (by omega) (by intro c eq; omega) (by omega)
  have p2 : Transfer (465+3456*j) := by
    refine source rem (by omega) (eligibleOdd (by omega) (by omega) ?_ (by omega))
      (by omega) (by omega) (by omega) ?_
    · intro c eq
      omega
    · intro k eq
      have hh := congrArg (fun u : Nat => u % 32) eq
      omega
  have p3 : Transfer (8383+62208*j) := by
    refine source rem (by omega) (eligibleOdd (by omega) (by omega) ?_ (by omega))
      (by omega) (by omega) (by omega) ?_
    · intro c eq
      omega
    · intro k eq
      have hh := congrArg (fun u : Nat => u % 32) eq
      omega
  have p4 : Transfer (134139+995328*j) := by
    refine source rem (by omega) (eligibleOdd (by omega) (by omega) ?_ (by omega))
      (by omega) (by omega) (by omega) ?_
    · intro c eq
      omega
    · intro k eq
      have hh := congrArg (fun u : Nat => u % 32) eq
      omega
  have p5 : Transfer (238425+1769472*j) := by
    refine source rem (by omega) (eligibleOdd (by omega) (by omega) ?_ (by omega))
      (by omega) (by omega) (by omega) ?_
    · intro c eq
      omega
    · intro k eq
      have hh := congrArg (fun u : Nat => u % 32) eq
      omega
  have p6 : Transfer (5587+41472*j) := by
    refine source rem (by omega) (eligibleOdd (by omega) (by omega) ?_ (by omega))
      (by omega) (by omega) (by omega) ?_
    · intro c eq
      omega
    · intro k eq
      have hh := congrArg (fun u : Nat => u % 32) eq
      omega
  have p7 : Transfer (309+2304*j) := by
    refine source rem (by omega) (eligibleOdd (by omega) (by omega) ?_ (by omega))
      (by omega) (by omega) (by omega) ?_
    · intro c eq
      omega
    · intro k eq
      have hh := congrArg (fun u : Nat => u % 32) eq
      omega
  have p8 : Transfer (3303+24576*j) := by
    rw [show 3303+24576*j=CollatzResidualBase0Rank0Phase103.a (25+192*j) by
      unfold CollatzResidualBase0Rank0Phase103.a; omega]
    apply source103 rem
    unfold CollatzResidualBase0Rank0Phase103.a
    exact eligibleOdd (by omega) (by omega) (by intro c eq; omega) (by omega)
  intro hx
  have hh0 := p0 (transport (Base0Rank1_128.r12_96L0 j) (Base0Rank1_128.r12_96R0 j) hx)
  have hh1 := p1 (transport (Base0Rank1_128.r12_96L1 j) (Base0Rank1_128.r12_96R1 j) hh0)
  have hh2 := p2 (transport (Base0Rank1_128.r12_96L2 j) (Base0Rank1_128.r12_96R2 j) hh1)
  have hh3 := p3 (transport (Base0Rank1_128.r12_96L3 j) (Base0Rank1_128.r12_96R3 j) hh2)
  have hh4 := p4 (transport (Base0Rank1_128.r12_96L4 j) (Base0Rank1_128.r12_96R4 j) hh3)
  have hh5 := p5 (transport (Base0Rank1_128.r12_96L5 j) (Base0Rank1_128.r12_96R5 j) hh4)
  have hh6 := p6 (transport (Base0Rank1_128.r12_96L6 j) (Base0Rank1_128.r12_96R6 j) hh5)
  have hh7 := p7 (transport (Base0Rank1_128.r12_96L7 j) (Base0Rank1_128.r12_96R7 j) hh6)
  have hh8 := p8 (transport (Base0Rank1_128.r12_96L8 j) (Base0Rank1_128.r12_96R8 j) hh7)
  exact transport (Base0Rank1_128.r12_96L9 j) (Base0Rank1_128.r12_96R9 j) hh8

theorem transferFamily (rem : Remaining0) {q n d t h δ : Nat}
    (good : Good q n d t h δ) : Transfer (Base0K1L15.a q) := by
  rcases good with ⟨reserve,large,odd,entry,rphase,phase⟩
  obtain ⟨xcut,ycut⟩ := Base0K1L15.returnCuts reserve large entry odd rphase
  let b := Base0K1L15.b h δ
  have pb : Transfer b := by
    change b%96=12 at phase
    rw [show b=12+96*(b/96) by omega]
    apply transfer12 rem (b/96)
    by_cases small : h=1
    · subst h
      have hb := Base0K1L15Odds.bLowPhase reserve.2.2.2.2 entry rphase
      change b%81=63 at hb
      omega
    · have hb := Base0K1L15Odds.bHighPhase (by omega : 2≤h) entry rphase
      change b%9=6 at hb
      omega
  intro hx
  have hxcut := (converges_shift (X (Base0K1L15.a q)) (n+h+43)).mpr hx
  rw [xcut] at hxcut
  apply (converges_shift (Y (Base0K1L15.a q)) (n+h+43)).mp
  rw [ycut]
  exact pb hxcut

theorem restore (rem : Remaining0) : Base0K1L15Even24.Remaining0 := by
  intro i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15 noOdds noEven24
  by_cases hit : Removed i
  · rcases hit with ⟨q,n,d,t,h,δ,rfl,good⟩
    exact transferFamily rem good
  · exact rem i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15 noOdds noEven24 hit

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 := by
  rw [Base0K1L15Even24.convergence_iff_remaining]
  exact ⟨fun old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15 noOdds noEven24 _ =>
    old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15 noOdds noEven24, restore⟩

def a (q : Nat) := Base0K1L15.a q

theorem noOldL15 {q n d t h δ : Nat} (good : Good q n d t h δ) :
    ¬Base0K1L15.Removed (a q) := by
  intro hit
  rcases hit with ⟨q',m,v,s,k,u,eq,oldGood⟩
  have qeq : q=q' := by
    unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
    omega
  subst q'
  rcases good with ⟨reserve,_,odd,entry,rphase,evenB⟩
  rcases oldGood with ⟨oldReserve,_,oldOdd,oldEntry,oldBranch⟩
  obtain ⟨_,_,sameT⟩ := Base0K1L15Odds.uniqueReserve reserve oldReserve
  have equalPow : 2^h*δ=2^k*u := by
    calc
      2^h*δ = Base0K1L15.e t+1 := entry.symm
      _ = Base0K1L15.e s+1 := by rw [sameT]
      _ = 2^k*u := oldEntry
  have sameH := Base0K1L15.uniqueOddPow h k δ u odd oldOdd equalPow
  have sameDelta : δ=u := by
    rw [sameH] at equalPow
    exact Nat.mul_left_cancel (Nat.pow_pos (by decide)) equalPow
  have sameR : Base0K1L15.R h δ=Base0K1L15.R k u := by
    rw [sameH,sameDelta]
  have sameB : Base0K1L15.b h δ=Base0K1L15.b k u := by
    rw [sameH,sameDelta]
  rcases oldBranch with direct | ⟨_,oldB,_,_,_⟩ <;> omega

theorem noOldOdds {q n d t h δ : Nat} (good : Good q n d t h δ) :
    ¬Base0K1L15Odds.Removed (a q) := by
  intro hit
  rcases hit with ⟨q',m,v,s,k,u,eq,oldGood⟩
  have qeq : q=q' := by
    unfold a Base0K1L15Odds.a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
    omega
  subst q'
  rcases good with ⟨reserve,_,odd,entry,rphase,evenB⟩
  rcases oldGood with ⟨oldReserve,_,oldOdd,oldEntry,_,oldB,_,_,_,_⟩
  obtain ⟨_,_,sameT⟩ := Base0K1L15Odds.uniqueReserve reserve oldReserve
  have equalPow : 2^h*δ=2^k*u := by
    calc
      2^h*δ = Base0K1L15.e t+1 := entry.symm
      _ = Base0K1L15.e s+1 := by rw [sameT]
      _ = 2^k*u := oldEntry
  have sameH := Base0K1L15.uniqueOddPow h k δ u odd oldOdd equalPow
  have sameDelta : δ=u := by
    rw [sameH] at equalPow
    exact Nat.mul_left_cancel (Nat.pow_pos (by decide)) equalPow
  have sameR : Base0K1L15.R h δ=Base0K1L15.R k u := by
    rw [sameH,sameDelta]
  have sameB : Base0K1L15.b h δ=Base0K1L15.b k u := by
    rw [sameH,sameDelta]
  omega

theorem noOld24 {q n d t h δ : Nat} (good : Good q n d t h δ) :
    ¬Base0K1L15Even24.Removed (a q) := by
  intro hit
  rcases hit with ⟨q',m,v,s,k,u,eq,oldGood⟩
  have qeq : q=q' := by
    unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
    omega
  subst q'
  rcases good with ⟨reserve,_,odd,entry,rphase,evenB⟩
  rcases oldGood with ⟨oldReserve,_,oldOdd,oldEntry,_,oldB⟩
  obtain ⟨_,_,sameT⟩ := Base0K1L15Odds.uniqueReserve reserve oldReserve
  have equalPow : 2^h*δ=2^k*u := by
    calc
      2^h*δ = Base0K1L15.e t+1 := entry.symm
      _ = Base0K1L15.e s+1 := by rw [sameT]
      _ = 2^k*u := oldEntry
  have sameH := Base0K1L15.uniqueOddPow h k δ u odd oldOdd equalPow
  have sameDelta : δ=u := by
    rw [sameH] at equalPow
    exact Nat.mul_left_cancel (Nat.pow_pos (by decide)) equalPow
  have sameR : Base0K1L15.R h δ=Base0K1L15.R k u := by
    rw [sameH,sameDelta]
  have sameB : Base0K1L15.b h δ=Base0K1L15.b k u := by
    rw [sameH,sameDelta]
  omega

theorem fresh {q n d t h δ : Nat} (good : Good q n d t h δ) :
    a q%2=1 ∧ Eligible0 (a q) ∧ a q%32≠15 ∧
    ¬Base0Direct27.Direct (a q) ∧ ¬Excluded (a q) ∧
    a q%128≠103 ∧ ¬Base0K1FirstCut.Retired (a q) ∧
    ¬Base0K1Q0.Removed (a q) ∧ ¬Base0K1Q3.Removed (a q) ∧
    ¬Base0K1Q6.Removed (a q) ∧ ¬Base0K1Direct17.Removed (a q) ∧
    ¬Base0K1L15.Removed (a q) ∧ ¬Base0K1L15Odds.Removed (a q) ∧ ¬Base0K1L15Even24.Removed (a q) ∧ Removed (a q) := by
  have original := good
  rcases good with ⟨reserve,_,_,_,_,_⟩
  obtain ⟨three,_,entry,_,_⟩ := reserve
  have phase := Base0K1Direct17.qPhase3 entry three
  refine ⟨by unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a; omega,
    Base0K1FirstCut.aEligible q,
    by unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a; omega,
    Base0K1FirstCut.aNotDirect q,
    ?_, by unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a; omega,
    ?_, ?_, ?_, ?_, Base0K1L15.noDirect17 original.1,
    noOldL15 original, noOldOdds original, noOld24 original, ⟨q,n,d,t,h,δ,rfl,original⟩⟩
  · intro hit
    have old := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at old
    omega
  · rintro ⟨v,nonzero,eq⟩
    have same : v=q := by
      unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
      omega
    rw [same] at nonzero
    exact nonzero three
  · rintro ⟨v,eq⟩
    have same : q=196608*v := by
      unfold a Base0K1L15.a Base0K1Direct17.a Base0K1Q0.a Base0K1FirstCut.a at eq
      omega
    omega
  · rintro ⟨v,eq⟩
    have same : q=Base0K1Q3.q v := by
      rw [Base0K1Q3.a_old_index] at eq
      unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
      omega
    have old := Base0K1Q3.q_phase v
    omega
  · rintro ⟨v,eq⟩
    have same : q=Base0K1Q6.q v := by
      rw [Base0K1Q6.a_old_index] at eq
      unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
      omega
    have old := Base0K1Q6.q_phase v
    omega

theorem controlGood : Good 8219263980345 0 22857068793 61783770225 1 67560552741171 := by
  unfold Good Base0K1L15.Reserve Base0K1L15.M Base0K1L15.e Base0K1L15.R Base0K1L15.b
  decide +kernel

theorem controlIndex : a 8219263980345 = 28405776316075569 := by decide

end Base0K1L15Even12
