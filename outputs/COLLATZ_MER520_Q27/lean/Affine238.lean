import Review238
import AffineData245

namespace Affine238
open TerrasClock (orbit)
set_option maxHeartbeats 1500000

theorem inverseAt {x l h v a : Nat} (hh : 0<h)
    (div : 2^l*x+1=3^h*v) (form : a+1=2^h*v) :
    0<a ∧ orbit a (h+l)=x := by
  obtain ⟨a',pos,eq,hit⟩ := MCMinimum.inverse hh div
  have same : a'=a := Nat.add_right_cancel (eq.trans form.symm)
  rw [←same]
  exact ⟨pos,hit⟩

/-- All indices and sources are explicit. No assumption on the exponent of 9i+7. -/
theorem physical (k : Nat) :
    0<u k ∧ orbit (u k) 9=y k ∧ orbit (y k) 3=p k ∧
    orbit (p k) 223=24*i k+17 ∧ orbit (u k) 238=27*i k+20 := by
  have hu := inverseAt (by decide : 0<8) (fourth k) (fifth k)
  have hy := inverseAt (by decide : 0<2) (second k) (third k)
  have hp := inverseAt (by decide : 0<141) (entry k) (first k)
  exact ⟨hu.1,hu.2,hy.2,hp.2,Review238.connect hu.2 hy.2 hp.2⟩

theorem family (k : Nat) :
    0<u k ∧ 9*(u k+1)<16*i k ∧ orbit (u k) 238=27*i k+20 ∧
    u (k+1)=u k+2^238 := by
  have h := physical k
  exact ⟨h.1,(price k).2,h.2.2.2.2,(formula k).2.2⟩

theorem at1137 (v : Nat) :
    let k := 1351+2048*v
    i k%2048=1137 ∧ 0<u k ∧ 9*(u k+1)<16*i k ∧ orbit (u k) 238=27*i k+20 := by
  let k := 1351+2048*v
  have g : k%2048=1351 := by unfold k; rw [Nat.add_mul_mod_self_left]
  have h := family k
  exact ⟨(phase1137 k).mpr g,h.1,h.2.1,h.2.2.1⟩
end Affine238
