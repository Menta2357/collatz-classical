import Mer469

namespace Mer470
open TerrasClock Mer422 Mer465 Mer466 Mer468

theorem upper {z n δ : Nat} (small : z < 54*2^(n+δ)) (hi : oddCount z n ≤ Q n) :
    orbit z n < H n δ := by
  rw [Nat.pow_add] at small
  have a : 2^n ≤ 2^n*2^δ := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  apply Nat.lt_of_mul_lt_mul_left (a := 2^n)
  rw [exact_book]
  calc
    _ < 3^oddCount z n*z + 2^n*3^oddCount z n := Nat.add_lt_add_left (Mer465.error z n) _
    _ = (z+2^n)*3^oddCount z n := by rw [Nat.add_mul,Nat.mul_comm z]
    _ ≤ 55*(2^n*2^δ)*3^Q n := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hi)
    _ = _ := by unfold H; ac_rfl

theorem terminal {z n δ : Nat} (hn : 321551≤n) (hd : δ≤47)
    (small : z < 54*2^(n+δ)) (hi : oddCount z n ≤ Q n)
    (h : oddCount (orbit z n) (8*u n) ≤ 5*u n) :
    orbit z (n+8*u n) < 2^goal (n+δ) := by
  let W := orbit z n
  let l := 8*u n
  have b : W+2^l ≤ 56*2^δ*3^Q n :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt (upper small hi)) _) (size n δ (by omega))
  have p : 3^oddCount W l ≤ 243^u n := by
    change _ ≤ (3^5)^u n
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) h
  rw [orbit_add]
  apply Nat.lt_of_mul_lt_mul_left (a := 2^l)
  rw [exact_book]
  calc
    _ < 3^oddCount W l*W + 2^l*3^oddCount W l := Nat.add_lt_add_left (Mer465.error W l) _
    _ = (W+2^l)*3^oddCount W l := by rw [Nat.add_mul,Nat.mul_comm W]
    _ ≤ _ := Nat.le_trans (Nat.mul_le_mul b p) (price n δ hn hd)

theorem raw (b δ D c : Nat) (hb : 6698≤b) (hd : δ≤47)
    (od : D%2=1) (small : ∀ i, i<2^(48*b+47+δ+1) → D*i+c<54*2^(48*b+47+δ)) : Raw b δ D c := by
  unfold Raw
  intro n k
  have sub : count (2^k) (fun j => miss n δ (D*(2^k+j)+c)) ≤
      count (2^k) (Mer462.land n (D*2^k+c) D (Mer464.E (u n) (H n δ))) := by
    apply mono
    intro j hj hit
    unfold miss at hit
    obtain ⟨hi,fail⟩ := of_decide_eq_true hit
    have high : 2^k+j < 2^(n+δ+1) := by
      rw [Nat.pow_succ]
      change 2^k+j < 2^k*2
      omega
    have tgt := upper (small _ high) hi
    have next : 5*u n ≤ oddCount (orbit (D*(2^k+j)+c) n) (8*u n) := by
      apply Nat.le_of_not_gt
      intro g
      exact Nat.not_lt_of_ge fail (terminal (by unfold n; omega) hd (small _ high) hi (Nat.le_of_lt g))
    unfold Mer462.land
    apply decide_eq_true
    rw [Nat.add_right_comm (D*2^k),← Nat.mul_add]
    exact (Mer464.member ..).mpr ⟨tgt,next⟩
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sub))
  apply Nat.le_trans (Mer464.transport (u n) (H n δ) b k (D*2^k+c) D hb
    (Nat.le_add_right n δ) od)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (size n δ (by unfold n; omega))))) _


theorem base (b δ : Nat) (hb : 6698≤b) (hd : δ≤47) : Mer469.Bound b δ 1 0 := by
  apply Mer469.combine _ _ _ _ (by decide)
  apply Mer468.reduce _ _ _ _ hb hd
  apply raw _ _ _ _ hb hd (by decide)
  intro i hi
  rw [Nat.pow_succ] at hi
  omega

def time (k : Nat) := Mer463.clock k + 8*u (Mer463.clock k)
def fails (k z : Nat) := decide (2^goal k ≤ orbit z (time k))
def pair (k j : Nat) :=
  fails k (3*(2^k+j)+2) || fails k (27*(2^k+j)+20)
def scale (k : Nat) := 1001^(Mer463.clock k/1000)*276520501248^Mer463.index k
def cost (k : Nat) :=
  let b := Mer463.index k
  let m := Mer463.clock k/1000
  1001^m*(48*276520161280^b*2^k+276520501248^b*(56*2^(k-k/625))) +
    276520501248^b*(999^m*2^k)

theorem aligned (k D c : Nat) (hk : 321551≤k)
    (h : Mer469.Bound (Mer463.index k) (k-Mer463.clock k) D c) :
    scale k*count (2^k) (fun j => fails k (D*(2^k+j)+c)) ≤ cost k := by
  have le := (Mer463.aligned k hk).2.1
  unfold Mer469.Bound at h
  dsimp only at h
  change Mer463.clock k ≤ k at le
  have eq : 48*Mer463.index k+47+(k-Mer463.clock k)=k := Nat.add_sub_of_le le
  rw [eq] at h
  unfold Mer469.failAt at h
  simp only [eq] at h
  unfold scale
  rw [Nat.mul_assoc]
  exact h

theorem octave (k : Nat) (hk : 321551≤k) :
    time k ≤ 179*k/100 ∧ scale k*count (2^k) (pair k) ≤ 2*cost k ∧
    scale k*count (2^k) (fun j => fails k (2^k+j)) ≤ cost k := by
  obtain ⟨hb,le,lt,_⟩ := Mer463.aligned k hk
  have hd : k-Mer463.clock k≤47 := by omega
  obtain ⟨hx,hy⟩ := Mer469.arms _ _ hb hd
  have direct := aligned k 1 0 hk (base _ _ hb hd)
  simp only [Nat.one_mul,Nat.add_zero] at direct
  refine ⟨by unfold time u; omega,?_,direct⟩
  have join := Mer462.union (2^k) (pair k)
    (fun j => fails k (3*(2^k+j)+2)) (fun j => fails k (27*(2^k+j)+20))
    (by intro j h; exact Bool.or_eq_true_iff.mp h)
  apply Nat.le_trans (Nat.mul_le_mul_left _ join)
  rw [Nat.mul_add,Nat.two_mul]
  exact Nat.add_le_add (aligned k 3 2 hk hx) (aligned k 27 20 hk hy)

end Mer470
