import Bank12J3424

namespace Bank12Books

open Nexo701 TernaryBridge Bank12J3424

structure Book (x z clock odds additive : Nat) : Prop where
  terminal : run clock x = z
  oddCount : (trace clock x).sum = odds
  balance : 2^clock * z = 3^odds * x + additive

def terminal39 (t : Nat) := 11633223393069498272538241710627978938505118830329 + 3^103 * t
def terminal35 (t : Nat) :=
  196089230526801090223525259451572846634226200530966 + 2^12 * 3^98 * t

private theorem affineBook (t x z clock odds additive x0 dx z0 dz : Nat)
    (hx : x = x0 + dx*t) (hz : z = z0 + dz*t)
    (h0 : 2^clock*z0 = 3^odds*x0 + additive)
    (h1 : 2^clock*dz = 3^odds*dx) : 2^clock*z = 3^odds*x + additive := by
  rw [hx, hz]
  simp only [Nat.mul_add, ← Nat.mul_assoc, h0, h1]
  ac_rfl

theorem books39 (t : Nat) :
    Book (X (w t)) (terminal39 t) 39 21 415563844300 ∧
    Book (Y (w t)) (terminal39 t) 39 19 413239321366 := by
  refine ⟨⟨(X39 t).1, ?_, ?_⟩, ⟨(Y39 t).1, ?_, ?_⟩⟩
  · rw [(X39 t).2]
    decide
  · refine affineBook t _ _ 39 21 415563844300
      611397346770628253838999083674703899089974534258684
      731328869830646677102273449966078344029743655944192
      11633223393069498272538241710627978938505118830329 (3^103) ?_ rfl ?_ ?_
    · unfold X w J
      omega
    · decide
    · decide
  · rw [(Y39 t).2]
    decide
  · refine affineBook t _ _ 39 19 413239321366
      5502576120935654284550991753072335091809770808328158
      6581959828475820093920461049694705096267692903497728
      11633223393069498272538241710627978938505118830329 (3^103) ?_ rfl ?_ ?_
    · unfold Y w J
      omega
    · decide
    · decide

theorem books35 (t : Nat) :
    Book (X (v t)) (terminal35 t) 35 21 43082024563 ∧
    Book (Y (v t)) (terminal35 t) 35 19 40757501629 := by
  refine ⟨⟨(X35 t).1, ?_, ?_⟩, ⟨(Y35 t).1, ?_, ?_⟩⟩
  · rw [(X35 t).2]
    decide
  · refine affineBook t _ _ 35 21 43082024563
      644105846803624827089645125188165424555693336502975
      770453459574673042543958860869613399471664098443264
      196089230526801090223525259451572846634226200530966 (2^12 * 3^98) ?_ rfl ?_ ?_
    · unfold X v J
      omega
    · decide
    · decide
  · rw [(Y35 t).2]
    decide
  · refine affineBook t _ _ 35 19 40757501629
      5796952621232623443806806126693488821001240028526777
      6934081136172057382895629747826520595244976885989376
      196089230526801090223525259451572846634226200530966 (2^12 * 3^98) ?_ rfl ?_ ?_
    · unfold Y v J
      omega
    · decide
    · decide

theorem bank12 {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (t : Nat) :
    delta t = 28051479 + 33554432*t ∧
    2^16*d t = 9*J t + 15 ∧ 81*(v t+1) = 64*J t ∧ 4*(w t+1) = 3*J t + 1 ∧
    (Book (X (v t)) (terminal35 t) 35 21 43082024563 ∧
      Book (Y (v t)) (terminal35 t) 35 19 40757501629) ∧
    (Book (X (w t)) (terminal39 t) 39 21 415563844300 ∧
      Book (Y (w t)) (terminal39 t) 39 19 413239321366) ∧
    P C (v t) ∧ P C (w t) := by
  obtain ⟨_, hj, hv, hw, _⟩ := admission t
  exact ⟨by unfold delta j; omega, hj, hv, hw, books35 t, books39 t, propagation stable t⟩

end Bank12Books
