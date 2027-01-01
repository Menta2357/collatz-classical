import Front4bBreakTwoRoutes

namespace CollatzCharacterBridge.Front4bShortBank

open StagedCylinder (Segment compose)
open Front4bBReentry (lift)

set_option maxHeartbeats 450000
set_option maxRecDepth 16000

def reserve (q : Nat) : Nat := 49*q+57

def additive : Nat → Nat
  | 0 => 0
  | k+1 => 3^(4*k)*73+32*additive k

/-- The short block and the source each get their own exact ledger. -/
theorem shortBlock {q : Nat} (guard : q%64=55) :
    ∃ Q D, Q%2=1 ∧ D%2=1 ∧ Q=3*D ∧ 32*reserve Q=81*reserve q ∧
      Segment (lift q) (lift Q) 4 5 73 ∧ Segment q D 3 5 19 := by
  let t := q/64
  let Q := 141+162*t
  let D := 47+54*t
  have coord : q=55+64*t := by
    have v := Nat.mod_add_div q 64
    rw [guard] at v
    exact v.symm
  have qp : 0<q := by omega
  have qo : q%2=1 := by omega
  have Qodd : Q%2=1 := by dsimp [Q]; omega
  have Dodd : D%2=1 := by dsimp [D]; omega
  have align : Q=3*D := by dsimp [Q,D]; omega
  have scaled : 32*reserve Q=81*reserve q := by dsimp [reserve,Q]; omega
  have original : Segment (lift q) (lift Q) 4 5 73 :=
    A2SecondSwitchWordCompiler.compile_word [1,1,2,1]
      (by unfold lift; omega) (by unfold lift; omega)
      (by unfold lift; omega) (by unfold lift; omega)
      (by intro a h; simp at h; omega)
      (by change 32*lift Q=81*lift q+73; dsimp [lift,Q]; omega)
  have source : Segment q D 3 5 19 :=
    A2SecondSwitchWordCompiler.compile_word [1,1,3] qp qo
      (by dsimp [D]; omega) Dodd (by intro a h; simp at h; omega)
      (by change 32*D=27*q+19; dsimp [D]; omega)
  exact ⟨Q,D,Qodd,Dodd,align,scaled,original,source⟩

/-- A further physical block with this ledger must satisfy the
original class. This is a necessary guard from the two real endpoints. -/
theorem guardFromBlock {q Q : Nat} (odd : q%2=1)
    (word : Segment (lift q) (lift Q) 4 5 73) : q%64=55 := by
  have qo : (lift q)%2=1 := by unfold lift; omega
  have Qodd := orbit_odd (lift q) qo 4
  rw [A2Header.physical_endpoint word.physical] at Qodd
  have book : 32*lift Q=81*lift q+73 := word.book
  unfold lift at book Qodd
  omega

/-- The required binary reserve realizes every one of the k physical
blocks, with total clocks 4*k and 5*k and their exact positive additive. -/
theorem repeatBlocks (k u d : Nat) (left : 1≤u) (oddD : d%2=1)
    {q : Nat} (odd : q%2=1) (input : reserve q=2^(5*k+u)*d) :
    ∃ Q, Q%2=1 ∧ reserve Q=2^u*(81^k*d) ∧
      Segment (lift q) (lift Q) (4*k) (5*k) (additive k) := by
  induction k generalizing q d with
  | zero =>
    exact ⟨q,odd,by simpa [Nat.pow_zero] using input,
      by exact ⟨A2Header.Physical.refl _,by simp [additive]⟩⟩
  | succ k ih =>
    have div : (2:Nat)^6 ∣ reserve q := by
      rw [input]
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 6≤5*(k+1)+u))
        (Nat.dvd_mul_right _ d)
    have phase := Nat.mod_eq_zero_of_dvd div
    change reserve q%64=0 at phase
    have guard : q%64=55 := by unfold reserve at phase; omega
    obtain ⟨P,_,Podd,_,_,scaled,word,_⟩ := shortBlock guard
    have reserveP : reserve P=2^(5*k+u)*(81*d) := by
      apply Nat.mul_left_cancel (by decide : 0<32)
      rw [scaled,input,show 5*(k+1)+u=5+(5*k+u) by omega,Nat.pow_add 2 5 (5*k+u)]
      change 81*(32*2^(5*k+u)*d)=32*(2^(5*k+u)*(81*d))
      ac_rfl
    have bankOdd : (81*d)%2=1 := by omega
    obtain ⟨Q,Qodd,hQ,tail⟩ := ih (d:=81*d) bankOdd Podd reserveP
    have full := compose word tail
    refine ⟨Q,Qodd,?_,?_⟩
    · simpa only [Nat.pow_succ 81 k,Nat.mul_assoc] using hQ
    · simpa only [Nat.mul_add,Nat.mul_one,Nat.add_comm (4*k) 4,
        Nat.add_comm (5*k) 5,additive] using full

/-- Every fixed odd cofactor has a maximal finite run, and the returned
pivot cannot execute another copy of the physical short block. -/
theorem maximalBank {q : Nat} (odd : q%2=1) :
    ∃ k u d Q, 1≤u ∧ u≤5 ∧ d%2=1 ∧ Q%2=1 ∧
      reserve q=2^(5*k+u)*d ∧ reserve Q=2^u*(81^k*d) ∧
      Segment (lift q) (lift Q) (4*k) (5*k) (additive k) ∧
      ∀ R, ¬Segment (lift Q) (lift R) 4 5 73 := by
  let d := oddPart (reserve q)
  have positive : 0<reserve q := by unfold reserve; omega
  obtain ⟨v,start⟩ := oddPart_factor (reserve q) positive
  change reserve q=2^v*d at start
  have do' : d%2=1 := (oddPart_pos_and_odd _ positive).2
  have nonzero : 1≤v := by
    by_cases z : v=0
    · rw [z,Nat.pow_zero,Nat.one_mul] at start
      unfold reserve at start
      omega
    · omega
  let k := (v-1)/5
  let u := v-5*k
  have low : 1≤u := by dsimp [k,u]; omega
  have high : u≤5 := by dsimp [k,u]; omega
  have split : v=5*k+u := by dsimp [k,u]; omega
  rw [split] at start
  obtain ⟨Q,Qodd,hQ,word⟩ := repeatBlocks k u d low do' odd start
  have bankOdd : (81^k*d)%2=1 := by simp [Nat.mul_mod,Nat.pow_mod,do']
  have cannot := P5R3S5.exact_reserve bankOdd hQ
  refine ⟨k,u,d,Q,low,high,do',Qodd,start,hQ,word,?_⟩
  intro R next
  have guard := guardFromBlock Qodd next
  have div : (64:Nat) ∣ reserve Q := by
    apply Nat.dvd_of_mod_eq_zero
    unfold reserve
    omega
  apply cannot.2
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (show u+1≤6 by omega)) div

/-- The five possible exit reserves fix five disjoint cofactor classes. -/
theorem exitClasses {Q u d : Nat} (low : 1≤u) (high : u≤5) (odd : d%2=1)
    (balance : reserve Q=2^u*d) :
    (u=1 ∧ Q%4=1) ∨ (u=2 ∧ Q%8=3) ∨ (u=3 ∧ Q%16=15) ∨
      (u=4 ∧ Q%32=7) ∨ (u=5 ∧ Q%64=23) := by
  have cases : u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 := by omega
  rcases cases with h|h|h|h|h
  all_goals
    rw [h] at balance
    simp only [reserve,Nat.reducePow] at balance
    omega

end CollatzCharacterBridge.Front4bShortBank
