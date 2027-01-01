import Mer516
import Mer517

namespace Mer518
open Mer273 (q q0)
open Mer272R (A B)
open CollatzCharacterBridge.CoberturaInverted (X)
open TerrasClock (orbit orbit_add oddCount exact_book)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

theorem floorOrbit (x s : Nat) : x ≤ 2^s*orbit x s := by
  rw [exact_book]
  exact Nat.le_trans (Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide : 0<3)))
    (Nat.le_add_right _ _)

theorem size (T s j : Nat) : j ≤ orbit (q (T+2^s*j)) s := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) : 0<2^s)
  calc
    2^s*j ≤ T+2^s*j := Nat.le_add_left _ _
    _ ≤ 3^292*(T+2^s*j) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<3))
    _ ≤ q (T+2^s*j) := Nat.le_add_left _ q0
    _ ≤ _ := floorOrbit _ _

theorem liftBooks (t n : Nat) :
    orbit (X (A t)) (399+n)=orbit (q t) n ∧
    orbit (X (B t)) (849+n)=orbit (Mer273.Rest.F (q t)) n := by
  rw [A,B,orbit_add _ 399,orbit_add _ 849,(Mer273.highHit t).1,(Mer273.highHit t).2]
  exact ⟨rfl,rfl⟩

def UniqueX (t s : Nat) : Prop :=
  ∀ i j : Nat, i≤399+s → j≤849+s →
    (orbit (X (A t)) i=orbit (X (B t)) j ↔ i=399+s ∧ j=849+s)

theorem rectangle {t s : Nat} (hs : 0<s)
    (meet : orbit (q t) s=orbit (Mer273.Rest.F (q t)) s)
    (prev : orbit (q t) (s-1)≠orbit (Mer273.Rest.F (q t)) (s-1))
    (large : 3^(849+s)<orbit (q t) s) : UniqueX t s := by
  have hx := (liftBooks t s).1
  have hy := (liftBooks t s).2.trans meet.symm
  have diff : orbit (X (A t)) (399+s-1)≠orbit (X (B t)) (849+s-1) := by
    rw [show 399+s-1=399+(s-1) by omega,show 849+s-1=849+(s-1) by omega,
      (liftBooks t (s-1)).1,(liftBooks t (s-1)).2]
    exact prev
  have bound : 3^(max (399+s) (849+s))<orbit (q t) s := by
    rw [max_eq_right (by omega : 399+s≤849+s)]
    exact large
  intro i j hi hj
  constructor
  · exact Mer517.largeRectangle hx hy diff bound hi hj
  · rintro ⟨rfl,rfl⟩
    exact hx.trans hy.symm

theorem progression (s : Nat) (hs : 30≤s) :
    ∃ d≥5, ∃ l, s=Mer513.steps d 1 l ∧ ∃ T<2^s, ∀ j : Nat, 3^(849+s)+1≤j →
      let t := T+2^s*j
      Mer513.GuardLang d 1 t l ∧ 3^(849+s)<orbit (q t) s ∧ UniqueX t s := by
  obtain ⟨d,hd,l,e,T,lt,h⟩ := Mer516.progression s hs
  refine ⟨d,hd,l,e,T,lt,?_⟩
  intro j hj
  obtain ⟨guard,meet,prev⟩ := h j
  have large : 3^(849+s)<orbit (q (T+2^s*j)) s := Nat.le_trans hj (size T s j)
  exact ⟨guard,large,rectangle (by omega) meet prev large⟩

end Mer518
