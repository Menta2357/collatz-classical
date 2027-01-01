import Mer482

namespace Mer483
open TerrasClock Mer482

theorem powers (d q w : Nat) (lo : 2^d*3^q≤w) (hi : w<2*2^d*3^q) :
    0<w ∧ d*7+11*q < (w.log2+1)*7 ∧ w.log2*5 < (d+1)*5+8*q := by
  have pos := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide : 0<2))
    (Nat.pow_pos (by decide : 0<3))) lo
  refine ⟨pos,?_,?_⟩
  · apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    calc
      _ = (2^d)^7*(2^11)^q := by rw [Nat.pow_add,Nat.pow_mul,Nat.pow_mul]
      _ ≤ (2^d)^7*(3^7)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = (2^d*3^q)^7 := by rw [Nat.mul_pow,← Nat.pow_mul 3,Nat.mul_comm 7 q,Nat.pow_mul 3]
      _ ≤ w^7 := Nat.pow_le_pow_left lo _
      _ < _ := by
        rw [Nat.pow_mul 2]
        exact Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)
  · apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    calc
      _ = (2^w.log2)^5 := Nat.pow_mul ..
      _ ≤ w^5 := Nat.pow_le_pow_left (Nat.log2_self_le (Nat.ne_of_gt pos)) _
      _ < (2*2^d*3^q)^5 := Nat.pow_lt_pow_left hi (by decide)
      _ = (2^(d+1))^5*(3^5)^q := by
        rw [Nat.mul_pow,Nat.pow_succ 2 d,Nat.mul_comm 2 (2^d),← Nat.pow_mul 3,
          Nat.mul_comm q 5,Nat.pow_mul 3]
      _ ≤ (2^(d+1))^5*(2^8)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [Nat.pow_add 2 ((d+1)*5),Nat.pow_mul,Nat.pow_mul]

def Geo (h t j : Nat) := 1000*h ≤ 1000*j+220*t+999 ∧ 1000*j+195*t ≤ 1000*h+999

theorem geometry {h t z : Nat} (lo : 2^h≤z) (hi : z<2^(h+1)) (le : t≤h)
    (good : bad t z=false) : 0<orbit z t ∧ Geo h t (orbit z t).log2 := by
  obtain ⟨a,b⟩ := Mer479.locate (w := orbit z t) le ⟨lo,hi,rfl⟩
  obtain ⟨pos,l,r⟩ := powers (h-t) (oddCount z t) (orbit z t) a b
  simp only [bad,outside,decide_eq_false_iff_not] at good
  exact ⟨pos,by unfold Geo; omega⟩

theorem next {z t : Nat} (pos : 0<z) (le : t≤z.log2) (good : bad t z=false) :
    0<orbit z t ∧ Geo z.log2 t (orbit z t).log2 :=
  geometry (Nat.log2_self_le (Nat.ne_of_gt pos)) Nat.lt_log2_self le good

def second (k : Nat) := 3*k/4
def third (k : Nat) := 56*k/100

theorem chain {k z : Nat} (hk : 1000≤k) (pos : 0<z) (lo : k≤z.log2) (hi : z.log2≤k+5)
    (g1 : bad k z=false) (g2 : bad (second k) (orbit z k)=false)
    (g3 : bad (third k) (orbit (orbit z k) (second k))=false) :
    second k ≤ (orbit z k).log2 ∧ third k ≤ (orbit (orbit z k) (second k)).log2 ∧
    0<orbit z (k+second k+third k) ∧
    100*((orbit z (k+second k+third k)).log2+1) ≤ 57*k := by
  obtain ⟨p1,a⟩ := next pos lo g1
  unfold Geo at a
  have s : second k ≤ (orbit z k).log2 := by unfold second; omega
  obtain ⟨p2,b⟩ := next p1 s g2
  unfold Geo at b
  have t : third k ≤ (orbit (orbit z k) (second k)).log2 := by
    unfold third
    have e : second k ≤ k := by unfold second; omega
    omega
  obtain ⟨p3,c⟩ := next p2 t g3
  unfold Geo at c
  rw [orbit_add z (k+second k),orbit_add z k]
  refine ⟨s,t,p3,?_⟩
  have es : 3*k ≤ 4*second k+3 := by unfold second; omega
  have et : 56*k ≤ 100*third k+99 := by unfold third; omega
  omega

theorem terminal {k z : Nat} (hk : 1000≤k) (pos : 0<z) (lo : k≤z.log2) (hi : z.log2≤k+5)
    (g1 : bad k z=false) (g2 : bad (second k) (orbit z k)=false)
    (g3 : bad (third k) (orbit (orbit z k) (second k))=false) :
    let s := k+second k+third k
    100*s ≤ 231*k ∧ orbit z s < 2^(57*k/100) := by
  intro s
  have bound := (chain hk pos lo hi g1 g2 g3).2.2.2
  constructor
  · unfold s second third
    omega
  · apply Nat.lt_of_lt_of_le Nat.lt_log2_self
    apply Nat.pow_le_pow_right (by decide)
    unfold s
    omega

end Mer483
