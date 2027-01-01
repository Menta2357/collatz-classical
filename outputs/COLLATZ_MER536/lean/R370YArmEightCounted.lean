import R370YArmEightAdaptive
namespace R370YArmEightCounted
open CollatzCharacterBridge.CoberturaInverted R370GlobalLeastHard R370XArmAdaptiveYFusion R370YArmEightAdaptive
set_option maxHeartbeats 3500000

def opposite (h : Nat) : Nat := 2^h*(if h%2=0 then 1 else 3)

theorem residue_from_original (v h : Nat) (hl : h≤17)
    (r : (9*(v+1))%2^(h+2)=opposite h) :
    (v+1)%2^(h+2)=opposite h := by
  have hh : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 ∨ h=10 ∨ h=11 ∨ h=12 ∨ h=13 ∨ h=14 ∨ h=15 ∨ h=16 ∨ h=17 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [opposite] at r ⊢ <;> omega

theorem excluded_residue (v h : Nat)
    (r : (v+1)%2^(h+2)=opposite h)
    (sm : ∀j<8+9*v,¬Hard j) : ¬Hard (8+9*v) := by
  let k := (v+1)/2^(h+2)
  let c := if h%2=0 then 1 else 3
  let u := c+4*k
  have e := Nat.mod_add_div (v+1) (2^(h+2))
  rw [r,show 2^(h+2)=2^h*4 by rw [pow_add]; norm_num] at e
  have kk : k=(v+1)/(2^h*4) := by dsimp [k];rw [pow_add];norm_num
  rw [←kk] at e
  have en : v+1=2^h*u := by
    calc
      v+1=2^h*c+2^h*4*k := e.symm
      _=2^h*u := by dsimp [u];ring
  have ph : 3^h*u%4=1 := by
    rw [Nat.mul_mod,powModFour]
    have uc : u%4=c := by
      dsimp [u,c]
      split <;> omega
    rw [uc]
    dsimp [c]
    split <;> decide
  exact excluded_adaptive v h u en ph sm

theorem counted_adaptive (i h : Nat) (hl : h≤17) (r9 : i%9=8)
    (guard : (i+1)%2^(h+2)=opposite h) (sm : ∀j<i,¬Hard j) : ¬Hard i := by
  have e := Nat.mod_add_div i 9
  let v := i/9
  have iv : i=8+9*v := by dsimp [v];omega
  rw [iv] at sm ⊢
  have r : 9*(v+1)%2^(h+2)=opposite h := by rw [show 9*(v+1)=i+1 by omega];exact guard
  exact excluded_residue v h (residue_from_original v h hl r) sm

theorem counted_ternary (i : Nat) (r9 : i%9=8)
    (g : i%27=26 ∨ i%243=98 ∨ i%243=215 ∨ i%243=206 ∨ i%243=233)
    (sm : ∀j<i,¬Hard j) : ¬Hard i := by
  have e := Nat.mod_add_div i 9
  let v := i/9
  have iv : i=8+9*v := by dsimp [v];omega
  rw [iv] at sm ⊢
  apply excluded_source_guard v _ sm
  dsimp [v] at *
  rcases g with g|g|g|g|g <;> omega
end R370YArmEightCounted
