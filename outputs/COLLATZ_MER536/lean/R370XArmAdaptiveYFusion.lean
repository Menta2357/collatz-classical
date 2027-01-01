import R370XArmAdaptiveOddRun
import R370RegionNineSixteenthsYBank
namespace R370XArmAdaptiveYFusion
open CollatzCharacterBridge.CoberturaInverted R370GlobalLeastHard R370AffineCertificate
open R370RegionNineSixteenthsYOnly
set_option maxHeartbeats 1500000

theorem powModFour (h : Nat) : 3^h%4=if h%2=0 then 1 else 3 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    by_cases e : h%2=0
    · have f : (h+1)%2≠0 := by omega
      simp [e,f]
    · have f : (h+1)%2=0 := by omega
      simp [e,f]

def residue (h : Nat) : Nat := 2^h*(if h%2=0 then 3 else 1)

theorem residue_arm (i h : Nat) (hi : 2≤i)
    (r : (i+1)%2^(h+2)=residue h) (sm : ∀j<i,¬Hard j) : Converges (X i) := by
  let k := (i+1)/2^(h+2)
  let c := if h%2=0 then 3 else 1
  let u := c+4*k
  have e := Nat.mod_add_div (i+1) (2^(h+2))
  rw [r,show 2^(h+2)=2^h*4 by rw [pow_add]; norm_num] at e
  have kk : k=(i+1)/(2^h*4) := by dsimp [k];rw [pow_add];norm_num
  rw [←kk] at e
  have en : i+1=2^h*u := by
    calc
      i+1=2^h*c+2^h*4*k := e.symm
      _=2^h*u := by dsimp [u];ring
  have phase : (3^h*u)%4=3 := by
    rw [Nat.mul_mod,powModFour]
    have uc : u%4=c := by
      dsimp [u,c]
      split <;> omega
    rw [uc]
    dsimp [c]
    split <;> decide
  exact R370XArmAdaptiveOddRun.armX i h u hi en phase sm

theorem bank_excludes_adaptive (r : YRow) (rs : List YRow)
    (mem : r∈rs) (good : goodBank rs) (v h : Nat)
    (hi : 2≤eval r.idx v)
    (guard : (eval r.idx v+1)%2^(h+2)=residue h)
    (sm : ∀ j<eval r.idx v,¬Hard j) : ¬Hard (eval r.idx v) :=
  arms_exclude _ (residue_arm _ h hi guard sm) (armY r v (bank_mem r rs mem good) sm)
end R370XArmAdaptiveYFusion
