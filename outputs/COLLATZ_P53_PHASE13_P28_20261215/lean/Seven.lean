import FourRank

/- A rank theorem for a graph of dependency formulas.
   The graph is explicit. No convergence or eligibility is claimed here. -/
namespace Seven
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def rank (w x : Nat) : Nat :=
  if x%2048=7 then w*(2*x+1) else Four.rank x

def extra : List Four.Row := [
  ⟨7,262144,1,55296⟩, ⟨7,262144,31,995328⟩,
  ⟨6151,131072,1297,27648⟩, ⟨6151,131072,11679,248832⟩,
  ⟨8199,32768,1729,6912⟩, ⟨8199,32768,13837,55296⟩]

def New (j i : Nat) : Prop :=
  ∃ e ∈ extra, ∃ t : Nat, j=e.b+e.s*t ∧ i=e.a+e.d*t

def Edge (j i : Nat) : Prop := (Four.Edge j i ∨ New j i) ∧ i%3≠2

def Fits (w : Nat) : Prop :=
  ∀ j i, Edge j i → 4096*rank w j < 729*rank w i

/-- Only sources eligible for a call into the new sector need a new bound. -/
def oldOK (e : Four.Row) : Bool :=
  decide (e.d%3=0 ∧ e.a%3=2) ||
  decide (e.b%Nat.gcd e.s 2048 ≠ 7%Nat.gcd e.s 2048) ||
  (Four.fixed e.a e.d &&
   decide (4096*(121*(2*e.b+1)) < 729*Four.rank e.a) &&
   decide (4096*(121*(2*e.s)) ≤ 729*(Four.weight e.a*(2*e.d))))

def newOK (e : Four.Row) : Bool :=
  decide (e.a%2048=7 ∧ e.d%2048=0) &&
  decide (e.b%Nat.gcd e.s 2048 ≠ 7%Nat.gcd e.s 2048) &&
  Four.fixed e.b e.s &&
  decide (4096*Four.rank e.b < 729*(24*(2*e.a+1))) &&
  decide (4096*(Four.weight e.b*(2*e.s)) ≤ 729*(24*(2*e.d)))

theorem checkedOld : Four.rows.all oldOK = true := by decide +kernel
theorem checkedNew : extra.all newOK = true := by decide +kernel

theorem expand (w a d t : Nat) :
    w*(2*(a+d*t)+1) = w*(2*a+1)+w*(2*d)*t := by
  rw [show 2*(a+d*t)+1 = (2*a+1)+2*d*t by
    rw [Nat.mul_assoc 2 d t,Nat.mul_add]; omega, Nat.mul_add, Nat.mul_assoc w (2*d) t]

theorem inBound {j i : Nat} (h : Four.Edge j i) (hi : i%3≠2) (hj : j%2048=7) :
    4096*(121*(2*j+1)) < 729*Four.rank i := by
  obtain ⟨e,he,t,rfl,rfl⟩ := h
  have hh := List.all_eq_true.mp checkedOld e he
  simp only [oldOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with ((⟨d,a⟩|out)|⟨⟨f,c⟩,s⟩)
  · exfalso
    apply hi
    rw [Nat.add_mod, Nat.mul_mod, d, a, Nat.zero_mul]
  · exact False.elim (Four.affineAvoid out hj)
  · have hs := Nat.mul_le_mul_right t s
    rw [Nat.mul_assoc 4096, Nat.mul_assoc 729] at hs
    rw [Four.affine f, expand, Nat.mul_add 4096, Nat.mul_add 729]
    exact Nat.add_lt_add_of_lt_of_le c hs

theorem outBound {j i : Nat} (h : New j i) :
    i%2048=7 ∧ j%2048≠7 ∧ 4096*Four.rank j < 729*(24*(2*i+1)) := by
  obtain ⟨e,he,t,rfl,rfl⟩ := h
  have hh := List.all_eq_true.mp checkedNew e he
  simp only [newOK,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with ⟨⟨⟨⟨⟨a,d⟩,out⟩,f⟩,c⟩,s⟩
  refine ⟨?_,Four.affineAvoid out,?_⟩
  · rw [Nat.add_mod, Nat.mul_mod, a, d, Nat.zero_mul]
  · have hs := Nat.mul_le_mul_right t s
    rw [Nat.mul_assoc 4096, Nat.mul_assoc 729] at hs
    rw [Four.affine f, expand, Nat.mul_add 4096, Nat.mul_add 729]
    exact Nat.add_lt_add_of_lt_of_le c hs

theorem sufficient {w : Nat} (lo : 24≤w) (hi : w≤121) : Fits w := by
  rintro j i ⟨h|h,tern⟩
  · have monotone : Four.rank i ≤ rank w i := by
      unfold rank
      split
      · rename_i h7
        have h1 : Four.weight i = 1 := by
          unfold Four.weight
          split <;> try omega
          split <;> try omega
          split <;> omega
        unfold Four.rank
        rw [h1]
        exact Nat.mul_le_mul_right _ (by omega)
      · exact Nat.le_refl _
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 monotone)
    by_cases hj : j%2048=7
    · rw [rank,if_pos hj]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi)) (inBound h tern hj)
    · rw [rank,if_neg hj]
      exact Four.contraction h
  · obtain ⟨ha,hb,hc⟩ := outBound h
    unfold rank
    rw [if_pos ha,if_neg hb]
    exact Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lo))

theorem witnessLow : New 31 7 :=
  ⟨⟨7,262144,31,995328⟩,List.mem_of_getElem? (i:=1) rfl,0,rfl,rfl⟩

theorem witnessHigh : Four.Edge 51207 8533 :=
  ⟨⟨8533,24576,51207,147456⟩,List.mem_of_getElem? (i:=44) rfl,0,rfl,rfl⟩

theorem obstruction : Four.Edge 11919367 17459 :=
  ⟨⟨17459,18432,11919367,12582912⟩,List.mem_of_getElem? (i:=28) rfl,0,rfl,rfl⟩

theorem necessary {w : Nat} (h : Fits w) : 24≤w ∧ w≤121 := by
  have lo := h 31 7 ⟨.inr witnessLow,by decide⟩
  have hi := h 51207 8533 ⟨.inl witnessHigh,by decide⟩
  change 4096*63 < 729*(w*15) at lo
  change 4096*(w*102415) < 729*(4096*17067) at hi
  omega

theorem exactInterval (w : Nat) : Fits w ↔ 24≤w ∧ w≤121 :=
  ⟨necessary,fun h => sufficient h.1 h.2⟩

theorem unfilteredImpossible (w : Nat) :
    ¬ (∀ j i, (Four.Edge j i ∨ New j i) → 4096*rank w j < 729*rank w i) := by
  intro h
  have lo := (necessary (w:=w) (fun j i e => h j i e.1)).1
  have hi := h 11919367 17459 (.inl obstruction)
  change 4096*(w*23838735) < 729*(4096*34919) at hi
  omega

theorem inadmissible (t : Nat) : (17459+18432*t)%3=2 := by omega

theorem wellFounded : WellFounded Edge := by
  refine Subrelation.wf ?_ (measure (rank 24)).wf
  intro j i he
  change rank 24 j < rank 24 i
  have step := sufficient (w:=24) (by decide) (by decide) j i he
  omega

end Seven
