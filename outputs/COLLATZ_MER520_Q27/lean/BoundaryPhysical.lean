import Boundary28
namespace Incoming
open TerrasClock (orbit shortcut)
set_option maxHeartbeats 2600000

theorem rate (i : Nat) :
    1000001*(2^49*(2^28*(24*i+17)+1)) < 3^49*(1000000*(16*i+11)) := by
  omega

theorem production {i t : Nat} (entry : 9*i+7=2^(4+162*t)) (root : t%3^45=seed28) :
    ∃ v, 0<v ∧ orbit v 77=orbit (16*i+11) 1 ∧
      1000001*(v+1)<1000000*(16*i+11) := by
  obtain ⟨_,⟨w,dv⟩,_⟩ := (exact28 entry).mpr root
  obtain ⟨v,pos,form,hit⟩ := MCMinimum.inverse (by decide : 0<49) dv
  have x : orbit (16*i+11) 1=24*i+17 := by
    change shortcut (16*i+11)=_
    unfold shortcut;split <;> omega
  rw [x] at dv
  refine ⟨v,pos,hit,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=3^49)
  rw [form,Nat.mul_left_comm (3^49) 1000001,Nat.mul_left_comm (3^49) (2^49),←dv]
  exact rate i

theorem entryExists (t : Nat) : ∃ i, 9*i+7=2^(4+162*t) := by
  have rem : 2^(4+162*t)%9 = 7 := by
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (2^162),
      show 2^162%9=1 by decide,Nat.one_pow]
  exact ⟨2^(4+162*t)/9,by omega⟩

theorem family (a : Nat) :
    ∃ i t, t=seed28+3^45*a ∧ 9*i+7=2^(4+162*t) ∧
      (∀ j l d, j≤4+162*t+4 → l≤27 → ¬Win (16*i+11) j l d) ∧
      Win (16*i+11) 1 28 49 ∧
      (∀ b, MCycle.MemberMin (27*i+20) b → 1000001*b < 1000000*(16*i+11)) := by
  let t := seed28+3^45*a
  have root : t%3^45=seed28 := by
    unfold t
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by decide)
  obtain ⟨i,entry⟩ := entryExists t
  refine ⟨i,t,rfl,entry,fun _ _ _ le cap => clear27 entry le cap,(exact28 entry).mpr root,?_⟩
  intro b least
  obtain ⟨v,pos,eq,price⟩ := production entry root
  have join : MCycle.same (27*i+20) (16*i+11) := ⟨4,0,(MCycle.hook i).1⟩
  have mem := (MCMinimum.sameAt _ _ 1).mp join
  have src : MCycle.same (27*i+20) v := by
    apply (MCMinimum.sameAt _ _ 77).mpr
    rw [eq]
    exact mem
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ_of_le (least.2.2 _ pos src))) price
end Incoming
