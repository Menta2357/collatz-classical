import ShadowBurdaDyadicInverseWholeBank
namespace ShadowBurdaDyadicInverseWholeCylindersV2
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaGenericCheck
open ShadowBurdaThreeBank (Bank banks)
open ShadowBurdaDyadicInverseWholeBank (Paid)
set_option maxHeartbeats 5000000
def dims (b : Bank) : Bool :=
  b.entries.all (fun e => decide (e.root.a<2048 ∧ e.root.d=2048 ∧ e.base.d%2=1)) &&
  b.pairs.all (fun r => decide (r.root.d=2^r.k ∧ r.root.a<r.root.d))
theorem dimsOK : banks.all dims=true := by decide +kernel
theorem cylinder (b : Bank) (bm : b∈banks) (e : Entry) (em : e∈b.entries)
    (r : PairRow) (rm : r∈b.pairs) :
    ∃ a : Nat, a<2^(11+r.k) ∧ ∀ w : Nat, Paid (a+2^(11+r.k)*w) := by
  have H := List.all_eq_true.mp dimsOK b bm
  simp only [dims,Bool.and_eq_true] at H
  obtain ⟨ea,ed,od⟩ := of_decide_eq_true (List.all_eq_true.mp H.1 e em)
  obtain ⟨rd,ra⟩ := of_decide_eq_true (List.all_eq_true.mp H.2 r rm)
  obtain ⟨t0,tl,C⟩ := DyadicSelector.existsAffine e.base.a e.base.d r.root.a r.k od
  have I : e.base.at t0%r.root.d=r.root.a := by
    unfold Prog.at
    rw [rd]
    exact C.trans (Nat.mod_eq_of_lt (by rwa [←rd]))
  let a:=e.root.at t0
  have exp : 2^(11+r.k)=2048*r.root.d := by rw [Nat.pow_add,rd]
  have lt : a<2^(11+r.k) := by
    unfold a Prog.at
    rw [ed,exp]
    have K : 2048*t0+2048≤2048*r.root.d := by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨a,lt,?_⟩
  intro w
  let t:=t0+r.root.d*w
  have J : e.root.at t=a+2^(11+r.k)*w := by
    unfold t a Prog.at
    rw [ed,exp,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have V : e.base.at t%r.root.d=r.root.a := by
    have Q : e.base.at t=e.base.at t0+r.root.d*(e.base.d*w) := by
      unfold t Prog.at; rw [Nat.mul_add]; ac_rfl
    rw [Q,Nat.add_mul_mod_self_left,I]
  exact ⟨b,bm,e,em,r,rm,t,e.base.at t/r.root.d,J.symm,affineOfMod r.root _ V⟩
end ShadowBurdaDyadicInverseWholeCylindersV2
