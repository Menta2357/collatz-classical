import NexoVeto84b
import NexoWall58
namespace NexoPair90
open NexoRest51 NexoCorridor50 K2Origin112
open CentralBridge (LiveNow)
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank weights522)
open NexoBridge78 (meet eqb)
open K2Period (Q)
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 8192
def M : Nat := 81*2^128
def ok (r n a b c d s t l h v u x y : Nat) := decide (
  n<M ∧ n%81=r ∧ (9*n+7)%2^128=0 ∧
  a%Q=0 ∧ b%Q=x ∧ c%Q=0 ∧ d%Q=y ∧
  a≤2^48*M ∧ b≤2^48*(n+1) ∧ c≤2^48*M ∧ d≤2^48*(n+1) ∧
  eqb (3*M) (X n) (3*a) (X b) s t=true ∧
  eqb (27*a) (Y b) (3*c) (X d) l h=true ∧
  eqb (27*M) (Y n) (27*c) (Y d) u v=true)
theorem price (i j k : Nat) (sl : TailBudget.Slack (2^490) i j) (size : k≤2^48*(j+1)) :
    newRank k < newRank i := by
  have ub : newRank k ≤ 2^36*(2*k+1) := Nat.mul_le_mul_right _ (TailSlack512.weightBound k)
  have lb : 1*(2*j+1) ≤ newRank j := Nat.mul_le_mul_right _ (AutoRank.baseBound (fun g => decide (j%g.m=g.r)) weights522)
  unfold TailBudget.Slack at sl
  omega
theorem form (j n : Nat) (small : n<M) (r : j%81=n%81)
    (dj : 2^1102 ∣ 9*j+7) (dn : (9*n+7)%2^128=0) : j=M*(j/M)+n := by
  have d : 2^128 ∣ 9*j+7 := dvd_trans (by decide +kernel : 2^128 ∣ 2^1102) dj
  have m := Nat.mod_eq_zero_of_dvd d
  have e : Nat.ModEq (2^128) (9*j+7) (9*n+7) := m.trans dn.symm
  have g : Nat.ModEq (2^128) (9*j) (9*n) := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 7) e
  have f : Nat.ModEq (2^128) j n := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd (2^128) 9 = 1) g
  have p : j%M=n%M := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 81 (2^128))).mp ⟨r,f⟩
  rw [Nat.mod_eq_of_lt small] at p
  exact (Nat.div_add_mod j M).symm.trans (congrArg (M*(j/M)+·) p)
def Admit (x y : Nat) := ∀ j k : Nat, j%Q=x → k%Q=y →
  (LiveNow j ∧ ¬K17FirstTwo.Candidate j) ∧ (LiveNow k ∧ ¬K17FirstTwo.Candidate k)
def Paid (r : Nat) := ∀ i z, Outside → Root i z → Below Corridor i → J z%81=r → Transfer (J z)
theorem bound (a b n q : Nat) (ha : a≤2^48*M) (hb : b≤2^48*(n+1)) :
    a*q+b≤2^48*(M*q+n+1) := by
  have e := Nat.mul_le_mul_right q ha
  rw [Nat.mul_assoc] at e
  omega
theorem give (r n a b c d s t l h v u x y : Nat)
    (test : ok r n a b c d s t l h v u x y=true) (adm : Admit x y) : Paid r := by
  unfold ok at test
  obtain ⟨small,rr,dn,ma,mb,mc,md,ha,hb,hc,hd,ex,em,ey⟩ := of_decide_eq_true test
  intro i z rem root ih res
  let q := J z/M
  have eq : J z=M*q+n := form _ _ small (res.trans rr.symm) ⟨_,jbook z⟩ dn
  have sl := NexoWall58.jSlack i z root
  rw [eq] at sl
  have e : (a*q+b)%Q=x := by rw [Nat.add_mod,Nat.mul_mod,ma,Nat.zero_mul,Nat.zero_mod,zero_add,Nat.mod_mod,mb]
  have f : (c*q+d)%Q=y := by rw [Nat.add_mod,Nat.mul_mod,mc,Nat.zero_mul,Nat.zero_mod,zero_add,Nat.mod_mod,md]
  obtain ⟨⟨la,oa⟩,lc,oc⟩ := adm _ _ e f
  have cone := K2Band.cone Corridor phase (extra rem) i ih
  have p := cone _ la oa (price _ _ _ sl (bound a b n q ha hb))
  have k := cone _ lc oc (price _ _ _ sl (bound c d n q hc hd))
  have xx := meet _ _ _ _ _ _ q ex
  have mm := meet _ _ _ _ _ _ q em
  have yy := meet _ _ _ _ _ _ q ey
  have Xeq (w r : Nat) : X r + 3*w*q=X (w*q+r) := by unfold X;ring
  have Yeq (w r : Nat) : Y r + 27*w*q=Y (w*q+r) := by unfold Y;ring
  rw [Xeq,Xeq] at xx
  rw [Yeq,Xeq] at mm
  rw [Yeq,Yeq] at yy
  rw [eq]
  exact fun hx => yy.mpr (k (mm.mp (p (xx.mp hx))))
end NexoPair90
