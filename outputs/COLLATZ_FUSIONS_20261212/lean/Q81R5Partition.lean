import Q81R5Historical
import Q81R5Complement
import Q81R5FirstThree

namespace CollatzCharacterBridge.Q81R5Partition

open StagedCylinder (Segment compose)
open Q81R5Historical (N Q Y costY band phases history)
open Q81R5FirstThree (Reduced Frontier)

set_option maxHeartbeats 600000
set_option maxRecDepth 15000

inductive PendingLow (k : Nat) : Prop
  | afterOne {A V U b c : Nat} :
      b+c≤6 → Segment (Y k) A 1 1 1 → Segment A V 1 b 1 → Segment V U 1 c 1 →
      Segment (N k) U 93 (139+b+c) (3^3*costY+2^138*(15+2^(1+b))) → PendingLow k
  | afterTwo {A : Nat} :
      Segment (Y k) A 1 2 1 →
      Segment (N k) A 91 140 (3*costY+2^138) → PendingLow k

theorem consume_strong {k A a : Nat} (edge : Segment (Y k) A 1 a 1) (strong : 4≤a) :
    Reduced (N k) (Q k) := by
  obtain ⟨large, floor, _, low, cap⟩ := band k
  have phase := (phases k).2.1
  have original := (history k).2
  by_cases four : a=4
  · subst a
    exact Or.inl (Q81R5Complement.valuation_four large floor low cap phase original edge).2
  by_cases six : a=6
  · subst a
    have eq := A2Header.physical_endpoint edge.physical
    obtain ⟨b,live,last⟩ :=
      Q81HighConsumers.physical_next A (eq ▸ step_pos _) (eq ▸ step_odd _)
    obtain ⟨wp,wo,wlt,originalBook,sourceBook⟩ :=
      Q81R5Historical.capture_next_six edge last live
    exact Or.inl (Or.inl (Or.inr ⟨_,_,_,_,_,_,_,_,wp,wo,wlt,
      step_pos A,step_odd A,originalBook,sourceBook⟩))
  by_cases seven : 7≤a
  · exact Or.inr
      (Q81R5Complement.valuation_at_least_seven large floor low cap phase original edge seven).2.2
  exact Or.inr (Q81R5Complement.valuation_at_least_five
    large floor low cap phase original edge (by omega)).2.2.2

/-- Every eighth historical parameter activates a paid or reduced cut. -/
theorem strong_family (h : Nat) : Reduced (N (8*h)) (Q (8*h)) := by
  obtain ⟨a,strong,edge⟩ := Q81R5Historical.first_at_least_four h
  exact consume_strong edge strong

/-- This subclass activates six physical doses before using the bank. -/
theorem six_bank_family (h : Nat) : Reduced (N (2622+4096*h)) (Q (2622+4096*h)) := by
  let k := 2622+4096*h
  obtain ⟨large, floor, _, low, cap⟩ := band k
  exact Or.inl (Q81R5Complement.six_dose_segment large floor low cap (phases k).2.1
    (history k).2 (Q81R5Historical.six_twos h)).2

private theorem under_three {k U j S B : Nat} (small : U<3*N k) (pos : 0<U)
    (odd : U%2=1) (book : Segment (N k) U j S B) : Reduced (N k) (Q k) := by
  obtain ⟨large, floor, _, _, _⟩ := band k
  exact Or.inr (Front4bB8Weak.consumeUnderThree (by omega) (by omega) small pos odd book)

private theorem after_one {k A : Nat} (first : Segment (Y k) A 1 1 1) :
    Reduced (N k) (Q k) ∨ PendingLow k := by
  have cap := (band k).2.2.2.2
  have large := (band k).1
  have eq := A2Header.physical_endpoint first.physical
  obtain ⟨b,_,second⟩ :=
    Q81HighConsumers.physical_next A (eq ▸ step_pos _) (eq ▸ step_odd _)
  let V := step A
  have pair : Segment (Y k) V 2 (1+b) 5 := compose first second
  by_cases strong : 6≤b
  · have scale : (128 : Nat)≤2^(1+b) :=
      Nat.pow_le_pow_right (by decide : 0<(2 : Nat)) (by omega : 7≤1+b)
    have price : 128*V≤9*Y k+5 := by
      simpa only [Nat.reducePow,pair.book] using Nat.mul_le_mul_right V scale
    exact Or.inl (under_three (by omega) (step_pos A) (step_odd A) (compose (history k).2 pair))
  obtain ⟨c,_,third⟩ := Q81HighConsumers.physical_next V (step_pos A) (step_odd A)
  let U := step V
  have tail : Segment (Y k) U 3 (1+b+c) (15+2^(1+b)) := by
    simpa only [Nat.pow_one,Nat.mul_one,Nat.reduceAdd,Nat.reduceMul] using compose pair third
  have full : Segment (N k) U 93 (139+b+c) (3^3*costY+2^138*(15+2^(1+b))) := by
    simpa only [←Nat.add_assoc,Nat.reduceAdd] using compose (history k).2 tail
  by_cases enough : 7≤b+c
  · have scale : (256 : Nat)≤2^(1+b+c) :=
      Nat.pow_le_pow_right (by decide : 0<(2 : Nat)) (by omega : 8≤1+b+c)
    have shift : (2 : Nat)^(1+b)≤64 :=
      Nat.pow_le_pow_right (by decide : 0<(2 : Nat)) (by omega : 1+b≤6)
    have price : 256*U≤27*Y k+(15+2^(1+b)) := calc
      _ ≤ 2^(1+b+c)*U := Nat.mul_le_mul_right U scale
      _ = _ := by simpa only [Nat.reducePow] using tail.book
    exact Or.inl (under_three (by omega) (step_pos V) (step_odd V) full)
  exact Or.inr (.afterOne (by omega) first second third full)

/-- Exhaust the first edge at the historical cut. Residual outputs
retain the original N and history, without asserting a later payment. -/
theorem partition (k : Nat) : Reduced (N k) (Q k) ∨
    Frontier (N k) (Y k) 90 138 costY ∨ PendingLow k := by
  by_cases sixBank : k%4096=2622
  · have eq : k=2622+4096*(k/4096) := by
      have h := Nat.mod_add_div k 4096
      omega
    rw [eq]
    exact Or.inl (six_bank_family (k/4096))
  obtain ⟨large, floor, _, low, cap⟩ := band k
  have phase := (phases k).2.1
  have ypos : 0<Y k := by omega
  obtain ⟨a,live,edge⟩ := Q81HighConsumers.physical_next (Y k) ypos (phases k).2.2
  by_cases strong : 4≤a
  · exact Or.inl (consume_strong edge strong)
  by_cases three : a=3
  · subst a
    rcases Q81R5FirstThree.classify large floor low cap phase (history k).2 edge with paid | frontier
    · exact Or.inl paid
    · exact Or.inr (Or.inl frontier)
  by_cases one : a=1
  · subst a
    rcases after_one edge with paid | pending
    · exact Or.inl paid
    · exact Or.inr (Or.inr pending)
  have two : a=2 := by omega
  subst a
  exact Or.inr (Or.inr (.afterTwo edge (Q81R5Complement.first_edge_book (history k).2 edge)))

end CollatzCharacterBridge.Q81R5Partition
