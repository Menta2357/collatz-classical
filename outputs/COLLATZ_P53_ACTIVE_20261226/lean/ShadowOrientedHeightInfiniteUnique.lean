import ShadowOrientedHeightPhysicalWords
namespace ShadowOrientedHeightInfiniteUnique
open ShadowOrientedHeightRun (cancelOdd)
open ShadowOrientedHeightPeriod ShadowOrientedHeightPhysicalWords ShadowOrientedHeightVariableEdge
set_option maxHeartbeats 1500000

theorem difference {w : Book} {c1 c2 d1 d2 : Nat} (odd : w.p%2=1)
    (lt : c1≤c2) (H1 : Holds w c1 d1) (H2 : Holds w c2 d2) :
    2^w.e∣c2-c1 := by
  unfold Holds at H1 H2
  apply cancelOdd odd
  refine ⟨d2-d1,?_⟩
  rw [Nat.mul_sub,Nat.mul_sub,H1,H2]
  have L := Nat.mul_le_mul_left w.p lt
  omega

theorem expLarge (n : Nat) : n<2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- Two distinct natural origins cannot realize the very same unbounded
    chain of odd affine prefix books. Coherence of the outputs is not
    required; only each shared prefix book and arbitrarily large precision. -/
theorem uniqueBooks (c1 c2 : Nat)
    (H : ∀ k, ∃ w : Book, k≤w.e ∧ w.p%2=1 ∧
        ∃ d1 d2, Holds w c1 d1 ∧ Holds w c2 d2) : c1=c2 := by
  have B : ∀ x y, x≤y → (∀ k, ∃ w : Book, k≤w.e ∧ w.p%2=1 ∧
        ∃ d1 d2, Holds w x d1 ∧ Holds w y d2) → x=y := by
    intro x y le h
    by_cases E : x=y
    · exact E
    · obtain ⟨w,prec,odd,d1,d2,h1,h2⟩ := h (y-x)
      have D := difference odd le h1 h2
      have L := Nat.le_of_dvd (by omega : 0<y-x) D
      have U := expLarge w.e
      omega
  by_cases h : c1≤c2
  · exact B c1 c2 h H
  · apply (B c2 c1 (by omega) ?_).symm
    intro k
    obtain ⟨w,prec,odd,d1,d2,h1,h2⟩ := H k
    exact ⟨w,prec,odd,d2,d1,h2,h1⟩

theorem bookPrec (n : Nat) (ss : List (Nat×Nat)) :
    ss.length≤(book (books n ss)).e ∧ (book (books n ss)).p%2=1 := by
  induction ss generalizing n with
  | nil => simp [books,book]
  | cons w ws ih =>
    rcases w with ⟨m,s⟩
    have H := ih m
    constructor
    · change ws.length+1≤m+22+(book (books m ws)).e
      omega
    · change ((book (books m ws)).p*3^(n+16+s))%2=1
      rw [Nat.mul_mod,H.2,Nat.pow_mod]
      simp

theorem actualExec : ∀ ss : List (Nat×Nat), ∀ n c d,
    ActualRun n ss c d → Exec (books n ss) c d := by
  intro ss
  induction ss with
  | nil => intro n c d H; exact H.1
  | cons w ws ih =>
    rcases w with ⟨m,s⟩
    intro n c d H
    obtain ⟨v,hv,rest⟩ := H
    exact ⟨v,hv.2.2.1,ih m v d rest⟩

/-- For unbounded shared real words, at most one natural core can
    realize all those words. In particular any one infinite mode/height
    sequence has at most one positive original, NOT necessarily one. -/
theorem uniqueActual (n c1 c2 : Nat)
    (H : ∀ k, ∃ ss : List (Nat×Nat), k≤ss.length ∧
        ∃ d1 d2, ActualRun n ss c1 d1 ∧ ActualRun n ss c2 d2) : c1=c2 := by
  apply uniqueBooks c1 c2
  intro k
  obtain ⟨ss,len,d1,d2,h1,h2⟩ := H k
  have B := bookPrec n ss
  exact ⟨book (books n ss),Nat.le_trans len B.1,B.2,d1,d2,
    book_sound _ _ _ (actualExec ss n c1 d1 h1),book_sound _ _ _ (actualExec ss n c2 d2 h2)⟩

/-- A common least residue of unbounded-depth prefixes must eventually
    equal the fixed positive origin; an unbounded sequence of residues
    cannot be realized by that origin. -/
theorem stabilize (c : Nat) (E r : Nat→Nat) (he : ∀ k, k≤E k)
    (hr : ∀ k, r k=c%2^(E k)) :
    ∀ k, c≤k → r k=c := by
  intro k le
  rw [hr]
  exact Nat.mod_eq_of_lt (by have H := expLarge (E k); have H2 := he k; omega)
end ShadowOrientedHeightInfiniteUnique
