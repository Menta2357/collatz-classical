import BoundaryPhysical
import CycleBridge
import WindowObstruction
import Arithmetic88
namespace Review88
open TerrasClock (orbit orbit_add shortcut)
set_option maxHeartbeats 800000
theorem one (i : Nat) : orbit (16*i+11) 1=24*i+17 := by
  change shortcut (16*i+11)=_
  unfold shortcut; split <;> omega

theorem enough (n : Nat) : 17 ≤ m n := by
  unfold m t seed
  omega

theorem large {i j : Nat} (entry : 9*i+7=2^j) (hj : 17 ≤ j) : 10000 ≤ i := by
  have big := Nat.pow_le_pow_right (by decide : 0<2) hj
  rw [← entry] at big
  clear entry
  omega

theorem connect {y v i : Nat} (hy : orbit y (7+1)=v)
    (hv : orbit v (49+28)=24*i+17) : orbit y 88=27*i+20 := by
  have hit := (MCycle.hook i).1
  rw [show 4=1+3 by decide,orbit_add,one] at hit
  rw [show 88=7+1+(49+28+3) by decide,orbit_add,hy,orbit_add,hv]
  exact hit

theorem source (n i : Nat) (entry : 9*i+7=2^(m n)) :
    ∃ y, 0<y ∧ 9*(y+1) < 16*i ∧ orbit y 88=27*i+20 := by
  have hi := large entry (enough n)
  obtain ⟨c,dv⟩ := params n i entry
  obtain ⟨v, _, ev, hv⟩ := MCMinimum.inverse (by decide : 0<49) dv
  obtain ⟨b,hb⟩ := admissible ev
  obtain ⟨y,pos,ey,hy⟩ := MCMinimum.inverse (by decide : 0<7) hb
  exact ⟨y,pos,price hi dv ev hb ey,connect hy hv⟩

theorem excluded (n i : Nat) : ¬MCycle.First i (m n) := by
  intro first
  obtain ⟨b,least,_,hi,_⟩ := MCycle.window first
  obtain ⟨y,pos,price,hit⟩ := source n i first.entry
  have le := least.2.2 y pos ⟨88,0,hit⟩
  exact Nat.not_lt_of_ge (Nat.mul_le_mul_left 9 (Nat.add_le_add_right le 1)) (Nat.lt_trans price hi)

theorem family (n : Nat) :
    ∃ i y, 9*i+7=2^(m n) ∧ 0<y ∧ 9*(y+1)<16*i ∧ orbit y 88=27*i+20 ∧
      ¬MCycle.First i (m n) := by
  obtain ⟨i,entry⟩ := Incoming.entryExists (t n)
  obtain ⟨y,pos,pr,hit⟩ := source n i entry
  exact ⟨i,y,entry,pos,pr,hit,excluded n i⟩
end Review88
