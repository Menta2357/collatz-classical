import Review88
import Arithmetic238

namespace Review238
open TerrasClock (orbit orbit_add)
set_option maxHeartbeats 1500000

theorem enough (n : Nat) : 17 ≤ m n := by
  unfold m t seed
  omega

theorem connect {u y p i : Nat} (hu : orbit u (8+1)=y)
    (hy : orbit y (2+1)=p) (hp : orbit p (141+82)=24*i+17) :
    orbit u 238=27*i+20 := by
  have hit := (MCycle.hook i).1
  rw [show 4=1+3 by decide,orbit_add,Review88.one] at hit
  rw [show 238=8+1+(2+1+(141+82+3)) by decide,orbit_add,hu,orbit_add,hy,orbit_add,hp]
  exact hit

/-- Only the entry equation is assumed. The first-failure hypothesis is not used. -/
theorem chain (n i : Nat) (entry : 9*i+7=2^(m n)) :
    ∃ w p y u : Nat, 2^82*(24*i+17)+1=3^141*w ∧ w%9=4 ∧
      p+1=2^141*w ∧ p%9=4 ∧ 9*y+5=8*p ∧ y%6561=3280 ∧
      3^8*(u+1)=2^8*(2*y+1) ∧ 0<u ∧
      orbit u 9=y ∧ orbit y 3=p ∧ orbit p 223=24*i+17 ∧
      16*i < 9*(y+1) ∧ 9*(u+1)<16*i ∧ orbit u 238=27*i+20 := by
  have hi := Review88.large entry (enough n)
  obtain ⟨c,dv⟩ := params n i entry
  obtain ⟨p,_,ep,hp⟩ := MCMinimum.inverse (by decide : 0<141) dv
  obtain ⟨mw,mp,b,db⟩ := mid ep
  obtain ⟨y,_,ey,hy⟩ := MCMinimum.inverse (by decide : 0<2) db
  obtain ⟨yp,my,d,dd⟩ := last ep db ey
  obtain ⟨u,pos,eu,hu⟩ := MCMinimum.inverse (by decide : 0<8) dd
  have link : 3^8*(u+1)=2^8*(2*y+1) := by
    change 2*y+1=3^8*d at dd
    rw [eu,dd,Nat.mul_left_comm (3^8)]
  have limits := price hi dv ep db ey dd eu
  exact ⟨_,p,y,u,dv,mw,ep,mp,yp,my,link,pos,hu,hy,hp,limits.1,limits.2,connect hu hy hp⟩

theorem source (n i : Nat) (entry : 9*i+7=2^(m n)) :
    ∃ u, 0<u ∧ 9*(u+1)<16*i ∧ orbit u 238=27*i+20 := by
  obtain ⟨_,_,_,u,_,_,_,_,_,_,_,pos,_,_,_,_,pr,hit⟩ := chain n i entry
  exact ⟨u,pos,pr,hit⟩

theorem excluded (n i : Nat) : ¬MCycle.First i (m n) := by
  intro first
  obtain ⟨b,least,_,hi,_⟩ := MCycle.window first
  obtain ⟨u,pos,pr,hit⟩ := source n i first.entry
  have le := least.2.2 u pos ⟨238,0,hit⟩
  exact Nat.not_lt_of_ge (Nat.mul_le_mul_left 9 (Nat.add_le_add_right le 1)) (Nat.lt_trans pr hi)

theorem family (n : Nat) :
    ∃ i u, 9*i+7=2^(m n) ∧ 0<u ∧ 9*(u+1)<16*i ∧ orbit u 238=27*i+20 ∧
      ¬MCycle.First i (m n) := by
  obtain ⟨i,entry⟩ := Incoming.entryExists (t n)
  obtain ⟨u,pos,pr,hit⟩ := source n i entry
  exact ⟨i,u,entry,pos,pr,hit,excluded n i⟩
end Review238
