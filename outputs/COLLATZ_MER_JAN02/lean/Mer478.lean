import Mer477
namespace Mer478
open TerrasClock Mer422

def p (x t : Nat) := 3^oddCount x t
def A (x t : Nat) := 2^t*orbit x t-p x t*x

theorem book (x t : Nat) : A x t = additive x t := by
  unfold A p
  rw [exact_book,Nat.add_sub_cancel_left]

theorem first (y D i t : Nat) :
    let x := y+D*(2*i)
    let z := shortcut y+slope y D*i
    p x (t+1) = (1+2*(y%2))*p z t ∧
    A x (t+1) = y%2*p z t + 2*A z t := by
  intro x z
  have parity : x%2=y%2 := by unfold x; rw [Nat.mul_left_comm D 2]; omega
  have step : orbit x 1=z := by
    change shortcut x=_
    unfold z slope shortcut
    rw [parity]
    unfold x
    rw [Nat.mul_left_comm D 2]
    split <;> try rw [Nat.mul_assoc 3 D i]
    all_goals omega
  constructor
  · unfold p x z
    rw [digit,Nat.pow_add]
    rcases Nat.mod_two_eq_zero_or_one y with h|h <;> rw [h] <;> rfl
  · have a : additive x 1=y%2 := by
      simp only [additive,orbit,parity]
      split <;> omega
    rw [book,book,Nat.add_comm t 1,additive_add,step,a,Nat.pow_one,Nat.mul_comm _ (y%2)]
    rfl

theorem lin (N a b : Nat) (f g : Nat → Nat) :
    total N (fun i => a*f i + b*g i)=a*total N f+b*total N g := by
  induction N with
  | zero => simp [total]
  | succ N ih =>
    rw [Mer422.succ,Mer422.succ,Mer422.succ,ih,Nat.mul_add a,Nat.mul_add b]
    omega

def P (h t y D : Nat) := total (2^h) (fun i => p (y+D*i) t)
def S (h t y D : Nat) := total (2^h) (fun i => A (y+D*i) t)

theorem progression (h t y D : Nat) (le : t≤h) (od : D%2=1) :
    P h t y D=2^(h+t) ∧ 4*S h t y D=t*2^(h+t) := by
  induction t generalizing h y D with
  | zero =>
    have base (N : Nat) : total N (fun _ => 1)=N ∧ total N (fun _ => 0)=0 := by
      induction N with
      | zero => exact ⟨rfl,rfl⟩
      | succ N ih => rw [Mer422.succ,Mer422.succ,ih.1,ih.2]; omega
    simpa [P,S,p,book,additive,oddCount] using
      (show total (2^h) (fun _ => 1)=2^h ∧ 4*total (2^h) (fun _ => 0)=0 from
        ⟨(base _).1,by rw [(base _).2]⟩)
  | succ t ih =>
    cases h with
    | zero => omega
    | succ h =>
      have branch (a : Nat) :
          total (2^h) (fun i => p (a+D*(2*i)) (t+1)) = (1+2*(a%2))*2^(h+t) ∧
          4*total (2^h) (fun i => A (a+D*(2*i)) (t+1)) =
            4*(a%2)*2^(h+t)+2*(t*2^(h+t)) := by
        obtain ⟨hp,hs⟩ := ih h (shortcut a) (slope a D) (by omega) (slopeOdd _ _ od)
        unfold P at hp
        unfold S at hs
        constructor
        · simp only [(first a D _ t).1]
          have e := lin (2^h) (1+2*(a%2)) 0 (fun i => p (shortcut a+slope a D*i) t) (fun _ => 0)
          simpa only [Nat.zero_mul,Nat.add_zero,hp] using e
        · simp only [(first a D _ t).2]
          rw [lin,hp,Nat.mul_add,← Nat.mul_assoc,Nat.mul_left_comm 4 2,hs]
      have shift (i : Nat) : y+D*(2*i+1)=y+D+D*(2*i) := by rw [Nat.mul_succ]; omega
      unfold P S
      rw [Nat.pow_succ 2 h,Nat.mul_comm (2^h),splitSum,splitSum,Nat.mul_add 4]
      simp only [shift,(branch y).1,(branch (y+D)).1,(branch y).2,(branch (y+D)).2]
      rw [show h+1+(t+1)=h+t+2 by omega,Nat.pow_add (2:Nat) (h+t) 2,
        Nat.succ_mul t,← Nat.mul_assoc t]
      rcases Nat.mod_two_eq_zero_or_one y with e|e
      · rw [e,show (y+D)%2=1 by omega]; omega
      · rw [e,show (y+D)%2=0 by omega]; omega

theorem octave (h t : Nat) (le : t≤h) :
    total (2^h) (fun i => p (2^h+i) t)=2^(h+t) ∧
    4*total (2^h) (fun i => A (2^h+i) t)=t*2^(h+t) := by
  simpa only [P,S,Nat.one_mul] using progression h t (2^h) 1 le (by decide)

end Mer478
