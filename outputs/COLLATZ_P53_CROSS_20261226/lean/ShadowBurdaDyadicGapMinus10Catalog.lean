import ShadowBurdaDyadicGapMinus10FreshV3
namespace ShadowBurdaDyadicGapMinus10Catalog
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapMeetCatalogV2 (RowCheck gapOK)
open ShadowBurdaDyadicGapMinus10Tail (TailOK)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
structure TailRow where
  f : PairRow
  m : Nat
  checks : List RowCheck
def okStep (r : TailRow) (k : Nat) (s : RowCheck) : Bool :=
  decide (s.k=k) && meet (large ShadowBurdaDyadicOddPort.bank.shape r.f.root) k s.x 0 &&
    meet (small ShadowBurdaDyadicOddPort.bank.shape r.f.root) k s.y 0 && gapOK s.x s.y
def valid (r : TailRow) : Bool :=
  decide (r.f∈ShadowBurdaDyadicOddPort.rows ∧ r.m<5) &&
    (List.range r.f.k).all (fun k => decide ((2*r.m+k)%5≠0) || r.checks.any (okStep r k))
private theorem noGap (x y : Prog) (H : gapOK x y=true) (v c : Nat)
    (C : c=1 ∨ c=3 ∨ c=9) : y.at v≠x.at v+c := by
  intro E
  simp only [Prog.at] at E
  rcases of_decide_eq_true H with ⟨A,D⟩|⟨A,D⟩|⟨D,A,B,F⟩
  · have L := Nat.mul_le_mul_right v D
    omega
  · have L := Nat.mul_le_mul_right v D
    omega
  · rw [D] at E
    omega
theorem sound (r : TailRow) (H : valid r=true) :
    r.f∈ShadowBurdaDyadicOddPort.rows ∧ r.m<5 ∧ TailOK r.f r.m := by
  simp only [valid,Bool.and_eq_true] at H
  have B := of_decide_eq_true H.1
  refine ⟨B.1,B.2,?_⟩
  intro s j hj J c q C L R
  have V := List.all_eq_true.mp H.2 j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true] at V
  have W := V.resolve_left (by intro h; exact of_decide_eq_true h J)
  obtain ⟨t,tm,K⟩ := List.any_eq_true.mp W
  simp only [okStep,Bool.and_eq_true] at K
  obtain ⟨⟨⟨_,U⟩,V⟩,Z⟩ := K
  have LL := meet_sound (large ShadowBurdaDyadicOddPort.bank.shape r.f.root) j t.x 0 U s
  have RR := meet_sound (small ShadowBurdaDyadicOddPort.bank.shape r.f.root) j t.y 0 V s
  rw [largeAt] at LL
  rw [smallAt] at RR
  change orbit (3*r.f.root.at s+2) j=t.x.at s at LL
  change orbit (r.f.root.at s+2) j=t.y.at s at RR
  rw [LL] at L
  rw [RR] at R
  exact noGap t.x t.y Z s c C (by omega)
end ShadowBurdaDyadicGapMinus10Catalog
