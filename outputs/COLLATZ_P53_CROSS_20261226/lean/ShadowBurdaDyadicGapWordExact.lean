import ShadowBurdaDyadicGapWordBookV2
namespace ShadowBurdaDyadicGapWordExact
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaDyadicGapMixedGrowthV2 (M L)
open ShadowBurdaDyadicGapWord (res Follows)
open ShadowBurdaDyadicGapWordBookV2 (D N intercept)
set_option maxHeartbeats 5000000
private theorem cancelOdd (k a b : Nat) (odd : a%2=1) (H : 2^k∣a*b) : 2^k∣b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    obtain ⟨v,E⟩ := H
    rw [Nat.pow_succ,show 2^k*2*v=2*(2^k*v) by ac_rfl] at E
    have H2 : (a*b)%2=0 := by rw [E]; omega
    rw [Nat.mul_mod,odd] at H2
    have be : b%2=0 := by simpa using H2
    let c:=b/2
    have B : b=2*c := by dsimp [c]; omega
    rw [B,show a*(2*c)=2*(a*c) by ac_rfl] at E
    have Ec := Nat.eq_of_mul_eq_mul_left (by decide : 0<(2:Nat)) E
    obtain ⟨s,S⟩ := ih c ⟨v,Ec⟩
    refine ⟨s,?_⟩
    rw [B,S,Nat.pow_succ]; ac_rfl
private theorem oddN (w : List Bool) : N w%2=1 := by
  unfold N
  induction w.length with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]; rfl
private theorem Dpow (w : List Bool) : D w=2^(14*w.length) := by
  unfold D M
  rw [Nat.pow_mul]
private theorem modEqOfLe (w : List Bool) (p q : Nat) (hp : Follows p w) (hq : Follows q w)
    (le : q≤p) : p%D w=q%D w := by
  have P := ShadowBurdaDyadicGapWordBookV2.book w p hp
  have Q := ShadowBurdaDyadicGapWordBookV2.book w q hq
  let xp:=orbit p (14*w.length)
  let xq:=orbit q (14*w.length)
  change D w*xp=N w*p+intercept w at P
  change D w*xq=N w*q+intercept w at Q
  have E : N w*p=N w*q+N w*(p-q) := by rw [←Nat.mul_add]; congr 1; omega
  have H : D w*xp=D w*xq+N w*(p-q) := by rw [P,Q,E]; ac_rfl
  have S : D w*(xp-xq)=N w*(p-q) := by
    rw [Nat.mul_sub_left_distrib,H,Nat.add_sub_cancel_left]
  have dvd : D w∣N w*(p-q) := ⟨xp-xq,S.symm⟩
  rw [Dpow] at dvd
  have V := cancelOdd (14*w.length) (N w) (p-q) (oddN w) dvd
  rw [←Dpow] at V
  obtain ⟨z,Z⟩ := V
  have G : p=q+D w*z := by omega
  rw [G,Nat.add_mul_mod_self_left]
theorem modEq (w : List Bool) (p q : Nat) (hp : Follows p w) (hq : Follows q w) :
    p%D w=q%D w := by
  rcases Nat.le_total q p with H|H
  · exact modEqOfLe w p q hp hq H
  · exact (modEqOfLe w q p hq hp H).symm
theorem cylinder (w : List Bool) : ∃ a, a<D w ∧ ∀ p : Nat, Follows p w ↔ p%D w=a := by
  obtain ⟨a,b,al,H⟩ := ShadowBurdaDyadicGapWord.word w
  have F : Follows a w := by simpa using (H 0).1
  refine ⟨a,al,?_⟩
  intro p
  constructor
  · intro P
    exact (modEq w p a P F).trans (Nat.mod_eq_of_lt al)
  · intro E
    have R := Nat.mod_add_div p (D w)
    rw [E] at R
    rw [←R]
    exact (H (p/D w)).1
theorem unique (p : Nat) (w z : List Bool) (len : w.length=z.length)
    (H : Follows p w) (J : Follows p z) : w=z := by
  induction w generalizing z p with
  | nil => cases z <;> simp_all
  | cons a w ih =>
    cases z with
    | nil => simp at len
    | cons b z =>
      have A : p%M=res a ∧ Follows (orbit p 14) w := H
      have B : p%M=res b ∧ Follows (orbit p 14) z := J
      have E : res a=res b := A.1.symm.trans B.1
      have K : a=b := by cases a <;> cases b <;> simp_all [res]
      have V : w=z := ih (orbit p 14) z (by simpa using len) A.2 B.2
      rw [K,V]
end ShadowBurdaDyadicGapWordExact
