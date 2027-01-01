import Mer467

namespace Mer468
open TerrasClock Mer465 Mer466 Mer422

def goal (k : Nat) := 63*k/80

theorem budget (n δ : Nat) (hn : 321551≤n) (hd : δ≤47) :
    6+δ+Mer467.up (Q n) ≤ goal (n+δ)+u n/14 := by
  unfold Mer467.up Q goal u
  omega

theorem groups (v : Nat) : 2^(v/14)*243^v ≤ 2^(8*v) := by
  let a := v/14
  let r := v%14
  have hv : v=14*a+r := by unfold a r; omega
  rw [Nat.pow_mul]
  change 2^a*243^v ≤ 256^v
  rw [hv,Nat.pow_add,Nat.pow_add 256,← Nat.mul_assoc,Nat.pow_mul 243,
    Nat.pow_mul 256,← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

theorem upper {i z n δ : Nat} (left : 2^(n+δ) ≤ i) (right : i < 2^(n+δ+1))
    (arm : z=3*i+2 ∨ z=27*i+20) (hi : oddCount z n ≤ Q n) :
    orbit z n < H n δ := by
  have d : 1 ≤ 2^δ := Nat.pow_pos (by decide)
  exact Nat.lt_of_lt_of_le (Mer465.arms left right arm).2
    (Nat.mul_le_mul (by omega : 54*2^δ+1 ≤ 55*2^δ) (Nat.pow_le_pow_right (by decide) hi))

theorem price (n δ : Nat) (hn : 321551≤n) (hd : δ≤47) :
    56*2^δ*3^Q n*243^u n ≤ 2^(8*u n)*2^goal (n+δ) := by
  calc
    _ ≤ 2^6*2^δ*2^Mer467.up (Q n)*243^u n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Mer467.ternary _))
    _ ≤ 2^(goal (n+δ)+u n/14)*243^u n := by
      rw [← Nat.pow_add,← Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (budget n δ hn hd))
    _ ≤ _ := by
      rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_comm (2^(8*u n))]
      exact Nat.mul_le_mul_left _ (groups _)

theorem terminal {i z n δ : Nat} (hn : 321551≤n) (hd : δ≤47)
    (left : 2^(n+δ) ≤ i) (right : i < 2^(n+δ+1))
    (arm : z=3*i+2 ∨ z=27*i+20) (hi : oddCount z n ≤ Q n)
    (h : oddCount (orbit z n) (8*u n) ≤ 5*u n) :
    orbit z (n+8*u n) < 2^goal (n+δ) := by
  let W := orbit z n
  let l := 8*u n
  have b : W+2^l ≤ 56*2^δ*3^Q n :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt (upper left right arm hi)) _) (size n δ (by omega))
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

def miss (n δ z : Nat) : Bool :=
  decide (oddCount z n ≤ Q n ∧ 2^goal (n+δ) ≤ orbit z (n+8*u n))

def Raw (b δ D c : Nat) : Prop :=
  let n := 48*b+47
  let k := n+δ
  84375^(u n)*(276520501248^b*count (2^k)
    (fun j => miss n δ (D*(2^k+j)+c))) ≤
    84375^(u n)*(48*276520161280^b*2^k) +
    276520501248^b*(56*2^δ*3^Q n*65536^(u n)*Mer462.limit n)

theorem raw (b δ D c : Nat) (hb : 6698≤b) (hd : δ≤47)
    (arm : (D=3 ∧ c=2) ∨ (D=27 ∧ c=20)) : Raw b δ D c := by
  unfold Raw
  intro n k
  have od : D%2=1 := by omega
  have sub : count (2^k) (fun j => miss n δ (D*(2^k+j)+c)) ≤
      count (2^k) (Mer462.land n (D*2^k+c) D (Mer464.E (u n) (H n δ))) := by
    apply mono
    intro j hj hit
    unfold miss at hit
    obtain ⟨hi,fail⟩ := of_decide_eq_true hit
    have low : 2^(n+δ) ≤ 2^k+j := Nat.le_add_right ..
    have high : 2^k+j < 2^(n+δ+1) := by
      rw [Nat.pow_succ]
      change 2^k+j < 2^k*2
      omega
    have ok : D*(2^k+j)+c=3*(2^k+j)+2 ∨ D*(2^k+j)+c=27*(2^k+j)+20 := by
      rcases arm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    have tgt := upper low high ok hi
    have next : 5*u n ≤ oddCount (orbit (D*(2^k+j)+c) n) (8*u n) := by
      apply Nat.le_of_not_gt
      intro g
      exact Nat.not_lt_of_ge fail (terminal (by unfold n; omega) hd low high ok hi (Nat.le_of_lt g))
    unfold Mer462.land
    apply decide_eq_true
    rw [Nat.add_right_comm (D*2^k),← Nat.mul_add]
    exact (Mer464.member ..).mpr ⟨tgt,next⟩
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sub))
  apply Nat.le_trans (Mer464.transport (u n) (H n δ) b k (D*2^k+c) D hb
    (Nat.le_add_right n δ) od)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (size n δ (by unfold n; omega))))) _

def Bound (b δ D c : Nat) : Prop :=
  let n := 48*b+47
  let k := n+δ
  276520501248^b*count (2^k) (fun j => miss n δ (D*(2^k+j)+c)) ≤
    48*276520161280^b*2^k + 276520501248^b*(56*2^(k-k/625))

theorem reduce (b δ D c : Nat) (hb : 6698≤b) (hd : δ≤47)
    (h : Raw b δ D c) : Mer468.Bound b δ D c := by
  let n := 48*b+47
  unfold Mer468.Bound
  dsimp only
  apply Nat.le_of_mul_le_mul_left _ (show 0<84375^u n from Nat.pow_pos (by decide))
  apply Nat.le_trans h
  rw [Nat.mul_add]
  apply Nat.add_le_add_left
  rw [Nat.mul_left_comm (84375^u n)]
  exact Nat.mul_le_mul_left _ (Mer467.tail n δ (by unfold n; omega) hd)

theorem arms (b δ : Nat) (hb : 6698≤b) (hd : δ≤47) :
    Mer468.Bound b δ 3 2 ∧ Mer468.Bound b δ 27 20 :=
  ⟨reduce b δ 3 2 hb hd (raw b δ 3 2 hb hd (by decide)),
   reduce b δ 27 20 hb hd (raw b δ 27 20 hb hd (by decide))⟩

end Mer468
