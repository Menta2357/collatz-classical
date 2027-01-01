import Mer493
import Mer482
namespace Mer494
open TerrasClock Mer422 Mer481 Mer493

def outside (M t q : Nat) := decide ((M+2)*t<2*M*q ∨ (M+2)*t<2*M*(t-q))
def bad (M t x : Nat) := outside M t (oddCount x t)
def high (M t a D i : Nat) := decide ((M+2)*t<2*M*oddCount (a+D*i) t)
def low (M t a D i : Nat) := decide ((M+2)*t<2*M*(t-oddCount (a+D*i) t))

theorem totalWeight (M k y D : Nat) (hm : 2≤M) (od : D%2=1) (f : Nat → Nat) (c : Nat)
    (value : ∀ s≤k, f s=c*W M k s) : tally k y D f = c*(2*M)^k := by
  induction k generalizing y D f c with
  | zero =>
    have h := value 0 (Nat.le_refl _)
    simpa [tally,total,List.range_succ,oddCount,W] using h
  | succ k ih =>
    have branch (z : Nat) :
        tally k (shortcut z) (slope z D) (fun s => f (z%2+s)) =
          c*(if z%2=1 then (M+1) else (M-1))*(2*M)^k := by
      apply ih _ _ (slopeOdd _ _ od)
      intro s hs
      rw [value _ (by omega)]
      unfold W
      split
      next h =>
        rw [h,show k+1-(1+s)=k-s by omega,Nat.pow_add (M+1),Nat.pow_one]
        ac_rfl
      next h =>
        rw [show z%2=0 by omega,Nat.zero_add,show k+1-s=k-s+1 by omega,Nat.pow_succ (M-1)]
        ac_rfl
    rw [branches,branch,branch,Nat.pow_succ,← Nat.add_mul,← Nat.mul_add]
    have eq : (if y%2=1 then (M+1) else (M-1))+(if (y+D)%2=1 then (M+1) else (M-1))=(2*M) := by
      split <;> split <;> omega
    rw [eq]
    ac_rfl

theorem period (M k y D : Nat) (hm : 2≤M) (od : D%2=1) :
    tally k y D (W M k) = (2*M)^k := by
  simpa using totalWeight M k y D hm od (W M k) 1 (by simp)



theorem odds (x t : Nat) : oddCount x t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => rw [oddCount]; split <;> omega

theorem upper (M t r a D : Nat) (hm : 2≤M) (hr : M^2*r≤t) (od : D%2=1) :
    2^r*count (2^t) (high M t a D) ≤ 2^t := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0<M by omega) (n:=t))
  rw [← Nat.mul_pow,Nat.mul_comm M 2,← period M t a D hm od,asTotal]
  unfold tally
  generalize 2^t=N
  induction N with
  | zero => simp [total]
  | succ N ih =>
    rw [Mer422.succ,Mer422.succ,Nat.mul_add (2^_),Nat.mul_add (M^_)]
    apply Nat.add_le_add ih
    split
    next h =>
      rw [Nat.mul_one,Nat.mul_comm]
      exact price M t _ r hm (odds ..) (Nat.le_of_lt (of_decide_eq_true h)) hr
    next => simp

theorem reflect (M t a D : Nat) (od : D%2=1) :
    count (2^t) (low M t a D) = count (2^t) (high M t a D) := by
  have eq := mirror t a D a D (fun s => if (M+2)*t<2*M*(t-s) then 1 else 0)
    (fun s => if (M+2)*t<2*M*s then 1 else 0) od od
    (by intro i j h; dsimp only; rw [show t-i=j by omega])
  rw [asTotal,asTotal]
  simpa only [low,high,decide_eq_true_eq,tally] using eq

theorem block (M t r a D : Nat) (hm : 2≤M) (hr : M^2*r≤t) (od : D%2=1) :
    2^r*count (2^t) (fun i => bad M t (a+D*i)) ≤ 2*2^t := by
  have incl := Mer462.union (2^t) (fun i => bad M t (a+D*i)) (high M t a D)
    (low M t a D) (by intro i; simp only [bad,outside,high,low,decide_eq_true_eq]; exact id)
  apply Nat.le_trans (Nat.mul_le_mul_left _ incl)
  rw [reflect M t a D od,Nat.mul_add,Nat.two_mul]
  have hi := upper M t r a D hm hr od
  exact Nat.add_le_add hi hi

theorem dyadic (M h t r : Nat) (hm : 2≤M) (le : t≤h) (hr : M^2*r≤t) :
    2^r*(band (bad M t) h).length ≤ 2*2^h := by
  let P := fun a i => bad M t (2^h+a+i)
  have g := Mer463.blocks P (2^r) 2 (2^t)
    (by intro a i u; simp [P,Nat.add_assoc])
    (fun a => by simpa only [P,Nat.one_mul] using block M t r (2^h+a) 1 hm hr (by decide))
    (2^(h-t))
  rw [← Nat.pow_add,Nat.add_sub_of_le le] at g
  rw [Mer482.length]
  simpa only [P,Nat.add_zero] using g

end Mer494
