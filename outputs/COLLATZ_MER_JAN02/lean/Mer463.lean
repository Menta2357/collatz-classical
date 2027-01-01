import Mer462
import Mer424

namespace Mer463
open TerrasClock Mer422 Mer451 Mer452 Mer462

theorem blocks (P : Nat → Nat → Bool) (C R L : Nat)
    (shift : ∀ a i u, P a (i+u) = P (a+i) u)
    (base : ∀ a, C*count L (P a) ≤ R*L) (m : Nat) :
    C*count (L*m) (P 0) ≤ R*(L*m) := by
  induction m with
  | zero => simp [count]
  | succ m ih =>
    rw [Nat.mul_succ L,Mer424.addCount,Nat.mul_add C,Nat.mul_add R]
    simp only [shift]
    exact Nat.add_le_add ih (base _)

theorem multiple (b a D m : Nat) (hb : 6698≤b) (od : D%2=1) (E : List Nat) :
    let n := 48*b+47
    276520501248^b*count (2^n*m) (land n a D E) ≤
      48*276520161280^b*(2^n*m) + 276520501248^b*(E.length*limit n) := by
  intro n
  obtain ⟨l,_,cert⟩ := Mer460.originals
  let P := fun i => high (table l) b (a+D*i) D
  have shift (i j u : Nat) : P i (j+u)=P (i+j) u := by
    unfold P high
    rw [Nat.mul_add D j,Nat.mul_add D i]
    simp only [Nat.add_assoc]
  have h := blocks P (276520501248^b) (48*276520161280^b) (2^n) shift
    (fun i => cert b (a+D*i) D hb od) m
  have eq : P 0 = high (table l) b a D := by simp [P]
  rw [eq] at h
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Mer462.split l b a D (2^n*m) (by omega) E))
  rw [Nat.mul_add]
  exact Nat.add_le_add_right h _

theorem bound (b k a D : Nat) (hb : 6698≤b) (hk : 48*b+47≤k) (od : D%2=1)
    (E : List Nat) :
    276520501248^b*count (2^k) (land (48*b+47) a D E) ≤
      48*276520161280^b*2^k + 276520501248^b*(E.length*limit (48*b+47)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.pow_add]
  exact multiple b a D (2^d) hb od E

def index (k : Nat) := (k-47)/48
def clock (k : Nat) := 48*index k+47

theorem aligned (k : Nat) (hk : 321551≤k) :
    6698≤index k ∧ clock k≤k ∧ k<clock k+48 ∧
    ∀ b : Nat, 48*b+47≤k → b≤index k := by
  unfold clock index
  refine ⟨by omega,by omega,by omega,?_⟩
  intro b h
  omega

def charge (k : Nat) (E : List Nat) :=
  48*276520161280^(index k)*2^k + 276520501248^(index k)*(E.length*limit (clock k))

theorem octave (k D c : Nat) (hk : 321551≤k) (od : D%2=1) (E : List Nat) :
    276520501248^(index k)*count (2^k)
      (fun u => decide (orbit (D*(2^k+u)+c) (clock k) ∈ E)) ≤ charge k E := by
  have eq : (fun u => decide (orbit (D*(2^k+u)+c) (clock k) ∈ E)) =
      land (clock k) (D*2^k+c) D E := by
    funext u
    unfold land
    rw [Nat.mul_add D,Nat.add_right_comm (D*2^k)]
  rw [eq]
  exact bound (index k) k (D*2^k+c) D (aligned k hk).1 (aligned k hk).2.1 od E

theorem arms (k : Nat) (hk : 321551≤k) (E : List Nat) :
    276520501248^(index k)*count (2^k)
      (fun u => decide (orbit (3*(2^k+u)+2) (clock k) ∈ E)) ≤ charge k E ∧
    276520501248^(index k)*count (2^k)
      (fun u => decide (orbit (27*(2^k+u)+20) (clock k) ∈ E)) ≤ charge k E :=
  ⟨octave k 3 2 hk (by decide) E, octave k 27 20 hk (by decide) E⟩

end Mer463
