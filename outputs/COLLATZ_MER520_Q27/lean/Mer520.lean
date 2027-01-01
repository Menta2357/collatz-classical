import Mer518
import Mer519

namespace Mer520
open Mer273 (q)
open Mer272R (A B)
open CentralBridge (LiveNow)
open TerrasClock (orbit)
open CollatzCharacterBridge.CoberturaInverted (Transfer)
open Mer518 (UniqueX)
set_option maxHeartbeats 1500000

def Contact (t s : Nat) : Prop :=
  (LiveNow (A t) ∧ ¬Mer399Renew.Updated (A t)) ∧
  orbit (q t) s=orbit (Mer273.Rest.F (q t)) s ∧
  orbit (q t) (s-1)≠orbit (Mer273.Rest.F (q t)) (s-1) ∧
  (Transfer (B t) → Transfer (A t))

theorem evenLine {s : Nat} (hs : 18≤s) (even : s%2=0) :
    ∃ T<2^s, ∀ j, Contact (T+2^s*j) s := by
  let d := s/2-4
  have hd : 5≤d := by unfold d; omega
  have e : s=Mer513.steps d 1 5 := by unfold Mer513.steps d; omega
  obtain ⟨T,lt,h⟩ := Mer515.progression (Mer512.Accept.leaf5 0) (by decide)
    hd (by decide : 1≤1)
  rw [e]
  refine ⟨T,lt,?_⟩
  intro j
  exact ⟨Mer513.fresh hd (by decide : 1≤1) (h j),Mer513.meet hd (h j),
    Mer516.predecessor hd (h j),Mer513.route hd (h j)⟩

theorem oddLine {s : Nat} (hs : 19≤s) (odd : s%2=1) :
    ∃ T<2^s, ∀ j, Contact (T+2^s*j) s := by
  obtain ⟨d,hd,e,T,lt,h⟩ := Mer519.oddClocks s hs odd
  refine ⟨T,lt,?_⟩
  intro j
  have a := h j
  rw [e] at a ⊢
  exact ⟨Mer519.fresh hd (by decide : 1≤1) a,Mer519.meet hd a,
    Mer519.predecessor hd a,Mer519.route hd a⟩

theorem lines (s : Nat) (hs : 18≤s) :
    ∃ T<2^s, ∀ j, Contact (T+2^s*j) s := by
  rcases Nat.mod_two_eq_zero_or_one s with even | odd
  · exact evenLine hs even
  · exact oddLine (by omega) odd

theorem progression (s : Nat) (hs : 18≤s) :
    ∃ T<2^s, ∀ j : Nat, 3^(849+s)+1≤j →
      let t := T+2^s*j
      (LiveNow (A t) ∧ ¬Mer399Renew.Updated (A t)) ∧ UniqueX t s ∧
      (LiveNow (B t) ∧ ¬Mer399Renew.Updated (B t) ∧ P53Balance.NewDown (A t) (B t)) ∧
      (Transfer (B t) → Transfer (A t)) := by
  obtain ⟨T,lt,h⟩ := lines s hs
  refine ⟨T,lt,?_⟩
  intro j hj
  obtain ⟨fresh,meet,prev,route⟩ := h j
  have large : 3^(849+s)<orbit (q (T+2^s*j)) s := Nat.le_trans hj (Mer518.size T s j)
  obtain ⟨live,ret,down,_⟩ := Mer508.source (T+2^s*j)
  exact ⟨fresh,Mer518.rectangle (by omega) meet prev large,⟨live,ret,down⟩,route⟩

end Mer520
