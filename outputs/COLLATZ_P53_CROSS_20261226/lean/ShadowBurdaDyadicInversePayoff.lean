import ShadowBurdaDyadicInverseTerminalV2
namespace ShadowBurdaDyadicInversePayoff
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 600000
set_option maxRecDepth 32768
private theorem odd3 (h : Nat) : 3^h%2=1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
theorem choose (h : Nat) : ∃ c0 : Nat, 0<c0 ∧ c0<131072 ∧ c0%2=1 ∧
    (3^h*c0)%131072=16387 := by
  obtain ⟨c0,cl,C⟩ := DyadicSelector.existsAffine 0 (3^h) 16387 17 (odd3 h)
  have E : (3^h*c0)%131072=16387 := by
    change (0+3^h*c0)%131072=16387 at C
    rwa [Nat.zero_add] at C
  have Q := Nat.mod_add_div (3^h*c0) 131072
  rw [E] at Q
  have odd : (3^h*c0)%2=1 := by
    let t:=3^h*c0/131072
    change 16387+131072*t=3^h*c0 at Q
    rw [←Q,show 131072*t=2*(65536*t) by omega,Nat.add_mul_mod_self_left]
  rw [Nat.mul_mod,odd3] at odd
  have co : c0%2=1 := by simpa using odd
  exact ⟨c0,by omega,cl,co,E⟩
theorem payoff (r : Row) (rm : r∈entries) (t p h c : Nat)
    (E : r.e.base.at t+1=2^r.sep*(2*p)) (ent : p+1=2^h*c)
    (hh : 13≤h) (C : (3^(h-1)*c)%131072=16387) : Transfer (r.e.root.at t) := by
  have Q := Nat.mod_add_div (3^(h-1)*c) 131072
  rw [C] at Q
  let w := 3^(h-1)*c/131072
  change 16387+131072*w=3^(h-1)*c at Q
  have pow : 3^h*c=3*(3^(h-1)*c) := by
    calc
      3^h*c=3^((h-1)+1)*c := by rw [show h-1+1=h by omega]
      _=3*(3^(h-1)*c) := by rw [Nat.pow_succ]; ac_rfl
  have form : 3^h*c=49161+393216*w := by rw [pow,←Q]; omega
  have ph : (3^h*c)%4=1 := by rw [form, show 393216*w=4*(98304*w) by omega,Nat.add_mul_mod_self_left]
  have J : ShadowBurdaAdjacentInverseWallV2.target h c=4096+32768*w := by
    unfold ShadowBurdaAdjacentInverseWallV2.target
    rw [form,show 49161+393216*w=9+12*(4096+32768*w) by omega,Nat.add_mul_div_left 9 _ (by decide : 0<12)]
    simp
  apply ShadowBurdaDyadicInverseBankV2.transfer r rm t p h c E ent hh ph
  rw [J]
  exact ShadowBurdaDyadicInverseTerminalV2.terminal w
end ShadowBurdaDyadicInversePayoff
