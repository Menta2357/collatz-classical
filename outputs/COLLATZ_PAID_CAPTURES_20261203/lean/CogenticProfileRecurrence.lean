import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.CogenticProfileRecurrence

open StagedCylinder (Segment offset shifted_segment_as)
open A2SecondSwitchWordCompiler (ValWord total cost compile_word)

set_option maxHeartbeats 450000
set_option maxRecDepth 16000

def seed (t : Nat) : Nat := 28615991547+103079215104*t
def first (t : Nat) : Nat := 87019221295+313456656384*t
def second (t : Nat) : Nat := 92925311023+334731302496*t

private def word : List Nat :=
  [1,2,1,2, 1,1,1,1,1, 2,2,2,2, 1,1,1, 2,2,2,2]

private theorem validWord : ValWord word := by
  intro a member
  simp [word] at member
  omega

/-- Both returns have their full physical books from the same seed. -/
theorem event_books (t : Nat) :
    Segment (seed t) (first t) 13 19 3125279 ∧ Segment (seed t) (second t) 20 30 8375867605 := by
  have firstBase : Segment 28615991547 87019221295 13 19 3125279 :=
    compile_word (word.take 13) (by decide) (by decide) (by decide) (by decide)
      (fun a mem => validWord a (List.mem_of_mem_take mem)) (by decide)
  have secondBase : Segment 28615991547 92925311023 20 30 8375867605 :=
    compile_word word (by decide) (by decide) (by decide) (by decide) validWord (by decide)
  constructor
  · simpa only [seed,first,offset,Nat.reducePow,Nat.reduceMul] using
      shifted_segment_as firstBase 15 1 t 35 1 16 14 (by decide) rfl rfl rfl
  · simpa only [seed,second,offset,Nat.reducePow,Nat.reduceMul] using
      shifted_segment_as secondBase 4 1 t 35 1 5 21 (by decide) rfl rfl rfl

private theorem affine_lt {x y dx dy t : Nat} (baseLt : x<y) (slopeLe : dx≤dy) :
    x+dx*t<y+dy*t :=
  Nat.add_lt_add_of_lt_of_le baseLt (Nat.mul_le_mul_right t slopeLe)

private theorem affine_le {x y dx dy t : Nat} (baseLe : x≤y) (slopeLe : dx≤dy) :
    x+dx*t≤y+dy*t :=
  Nat.add_le_add baseLe (Nat.mul_le_mul_right t slopeLe)

private theorem window {B d t : Nat} (baseLower : 28615991547≤B)
    (slopeLower : 103079215104≤d) (baseUpper : B<114463966188) (slopeUpper : d≤412316860416) :
    seed t≤B+d*t ∧ B+d*t<4*seed t := by
  refine ⟨affine_le baseLower slopeLower,?_⟩
  simpa only [seed,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul] using
    affine_lt (t := t) baseUpper slopeUpper

theorem event_heights (t : Nat) :
    seed t≤first t ∧ first t<4*seed t ∧ seed t≤second t ∧ second t<4*seed t := by
  have firstHeight : seed t≤first t ∧ first t<4*seed t :=
    window (B := 87019221295) (d := 313456656384) (by decide) (by decide) (by decide) (by decide)
  have secondHeight : seed t≤second t ∧ second t<4*seed t :=
    window (B := 92925311023) (d := 334731302496) (by decide) (by decide) (by decide) (by decide)
  exact ⟨firstHeight.1,firstHeight.2,secondHeight.1,secondHeight.2⟩

/-- The immediately preceding odd cuts are both strictly above the
    window, so returns 13 and 20 really are entries from outside. -/
theorem outside_predecessors (t : Nat) :
    4*seed t<orbit (seed t) 12 ∧ 4*seed t<orbit (seed t) 19 := by
  have base₁ : Segment 28615991547 116025628393 12 17 998069 :=
    compile_word (word.take 12) (by decide) (by decide) (by decide) (by decide)
      (fun a mem => validWord a (List.mem_of_mem_take mem)) (by decide)
  have base₂ : Segment 28615991547 123900414697 19 28 2702477383 :=
    compile_word (word.take 19) (by decide) (by decide) (by decide) (by decide)
      (fun a mem => validWord a (List.mem_of_mem_take mem)) (by decide)
  have prior₁ : Segment (seed t) (116025628393+417942208512*t) 12 17 998069 := by
    simpa only [seed,offset,Nat.reducePow,Nat.reduceMul] using
      shifted_segment_as base₁ 17 1 t 35 1 18 13 (by decide) rfl rfl rfl
  have prior₂ : Segment (seed t) (123900414697+446308403328*t) 19 28 2702477383 := by
    simpa only [seed,offset,Nat.reducePow,Nat.reduceMul] using
      shifted_segment_as base₂ 6 1 t 35 1 7 20 (by decide) rfl rfl rfl
  rw [A2Header.physical_endpoint prior₁.physical,A2Header.physical_endpoint prior₂.physical]
  constructor
  · simpa only [seed,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul] using
      (affine_lt (t := t) (by decide : 114463966188<116025628393)
        (by decide : 412316860416≤417942208512))
  · simpa only [seed,Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul] using
      (affine_lt (t := t) (by decide : 114463966188<123900414697)
        (by decide : 412316860416≤446308403328))

/-- Exact positive-prime reserve: the indicated power divides, and the next
    power does not divide. Used below with primes 2 and 3. -/
def ExactReserve (p k A : Nat) : Prop := p^k ∣ A ∧ ¬ p^(k+1) ∣ A

def FixedProfile (A : Nat) : Prop :=
  ExactReserve 2 1 (A-1) ∧ ExactReserve 3 4 (A-1) ∧
  ExactReserve 2 4 (A+1) ∧ ExactReserve 3 0 (A+1) ∧
  ExactReserve 2 2 (A+5) ∧ ExactReserve 3 1 (A+5) ∧
  ExactReserve 2 1 (A+7) ∧ ExactReserve 3 0 (A+7)

private theorem reserve_from_stride {p k baseNum stride n : Nat}
    (deep : p^(k+1) ∣ stride) (lower : p^k ∣ baseNum) (upper : ¬ p^(k+1) ∣ baseNum) :
    ExactReserve p k (baseNum+stride*n) := by
  have hi := Nat.dvd_trans deep (Nat.dvd_mul_right stride n)
  have lo := Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : k≤k+1)) hi
  exact ⟨(Nat.dvd_add_iff_left lo).1 lower, fun next => upper ((Nat.dvd_add_iff_left hi).2 next)⟩

private theorem sub_one_shift {A a d : Nat} (shape : A=a+d) (positive : 1≤a) :
    A-1=(a-1)+d := by
  rw [shape,Nat.add_comm a,Nat.add_sub_assoc positive,Nat.add_comm]

private theorem add_shift {A a d : Nat} (shape : A=a+d) (k : Nat) :
    A+k=(a+k)+d := by rw [shape]; ac_rfl

theorem exact_profile {A : Nat} (dyadic : A%32=15) (ternary : A%243=82) :
    FixedProfile A := by
  have dShape : A=15+32*(A/32) := by simpa only [dyadic] using (Nat.mod_add_div A 32).symm
  have tShape : A=82+243*(A/243) := by simpa only [ternary] using (Nat.mod_add_div A 243).symm
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [sub_one_shift dShape (by decide)]
    exact reserve_from_stride (by decide) (by decide) (by decide)
  · rw [sub_one_shift tShape (by decide)]
    exact reserve_from_stride (by decide) (by decide) (by decide)
  · rw [add_shift dShape 1]
    exact reserve_from_stride (by decide) (by decide) (by decide)
  · rw [add_shift tShape 1]
    exact reserve_from_stride (by decide) (by decide) (by decide)
  · rw [add_shift dShape 5]
    exact reserve_from_stride (by decide) (by decide) (by decide)
  · rw [add_shift tShape 5]
    exact reserve_from_stride (by decide) (by decide) (by decide)
  · rw [add_shift dShape 7]
    exact reserve_from_stride (by decide) (by decide) (by decide)
  · rw [add_shift tShape 7]
    exact reserve_from_stride (by decide) (by decide) (by decide)

private theorem residue_step (a d t m : Nat) (zero : d%m=0) :
    (a+d*t)%m=a%m := by
  rw [Nat.add_mod,Nat.mul_mod d t m,zero,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]

theorem events (t : Nat) :
    first t<second t ∧
    first t%32=15 ∧ second t%32=15 ∧ first t%243=82 ∧ second t%243=82 ∧
    FixedProfile (first t) ∧ FixedProfile (second t) := by
  have order : first t<second t := affine_lt (by decide) (by decide)
  have d₁ : first t%32=15 := residue_step _ _ _ _ (by decide)
  have d₂ : second t%32=15 := residue_step _ _ _ _ (by decide)
  have r₁ : first t%243=82 := residue_step _ _ _ _ (by decide)
  have r₂ : second t%243=82 := residue_step _ _ _ _ (by decide)
  exact ⟨order,d₁,d₂,r₁,r₂,exact_profile d₁ r₁,exact_profile d₂ r₂⟩

/-- A rank that is nondecreasing in height on this fixed profile cannot
    strictly decrease between the two certified readmissions. -/
theorem no_strict_decrease (t : Nat) (rank : Nat → Nat)
    (monotoneOnProfile : ∀ u v, FixedProfile u → FixedProfile v → u≤v → rank u≤rank v) :
    ¬ rank (second t)<rank (first t) := by
  obtain ⟨order,_,_,_,_,h₁,h₂⟩ := events t
  exact Nat.not_lt_of_ge (monotoneOnProfile _ _ h₁ h₂ (Nat.le_of_lt order))

end CollatzCharacterBridge.CogenticProfileRecurrence
