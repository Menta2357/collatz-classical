import Std
namespace SignedShadowAlignment

def step (z : Int) := if z%2=0 then z/2 else (3*z+1)/2
def run : Nat → Int → Int
  | 0,z => z
  | n+1,z => run n (step z)
def odds : Nat → Int → Nat
  | 0,_ => 0
  | n+1,z => odds n (step z)+(if z%2=0 then 0 else 1)

theorem cylinder (n : Nat) (z q : Int) :
    run n (z+2^n*q)=run n z+3^(odds n z)*q := by
  induction n generalizing z q with
  | zero => simp [run,odds]
  | succ n ih =>
    let u : Int := 2^n*q
    have scale : (2:Int)^(n+1)*q=2*u := by dsimp [u]; rw [Int.pow_succ]; ac_rfl
    rw [scale]
    by_cases ev : z%2=0
    · have h : step (z+2*u)=step z+u := by unfold step; split <;> omega
      simp only [run,odds,h,if_pos ev,Nat.add_zero]
      exact ih (step z) q
    · have h : step (z+2*u)=step z+2^n*(3*q) := by
        rw [show (2:Int)^n*(3*q)=3*u by dsimp [u]; ac_rfl]
        unfold step; split <;> omega
      simp only [run,odds,h,if_neg ev,Int.pow_succ,ih,Int.mul_assoc]

private theorem minusOne (n : Nat) : run n (-1) = -1 ∧ odds n (-1)=n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [run,odds,show step (-1) = -1 by decide,show ((-1:Int)%2=0)=False by decide,if_false,ih.1,ih.2,true_and]

private theorem powSum (x : Int) (a b : Nat) : x^(a+b)=x^a*x^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ,Int.pow_succ,ih,Int.pow_succ,Int.mul_assoc]

theorem align (a b c q R : Int) (p j : Nat)
    (entry : a*q+b=2^j*R-1)
    (count : odds j (c-3^p*(b+1))+p=j) :
    run j (a*q+b)=3^j*R-1 ∧
    run j (3^p*(a*q)+c)=3^j*R+run j (c-3^p*(b+1)) := by
  let T := c-3^p*(b+1)
  have mul := congrArg ((3:Int)^p * ·) (show a*q=(2:Int)^j*R-(b+1) by omega)
  dsimp only at mul
  rw [Int.mul_sub] at mul
  have e : 3^p*(a*q)+c=T+2^j*(3^p*R) := by
    dsimp [T]; rw [show (2:Int)^j*(3^p*R)=3^p*(2^j*R) by ac_rfl]; omega
  constructor
  · rw [entry,show (2:Int)^j*R-1= -1+2^j*R by omega,cylinder,(minusOne j).1,(minusOne j).2]; omega
  · rw [e,cylinder,← Int.mul_assoc,← powSum,show odds j T+p=j from count]; exact Int.add_comm _ _

set_option maxRecDepth 8192 in
theorem cut32 (q : Int) :
    run 32 (9*(1+2^32*q)-1)=3^17*q+2 ∧
    run 32 ((1+2^32*q)-10)=3^4*(3^17*q)-7 := by
  have l := cylinder 32 8 (9*q)
  have r := cylinder 32 (-9) q
  change run 32 (8+2^32*(9*q))=2+14348907*(9*q) at l
  change run 32 (-9+2^32*q)= -7+10460353203*q at r
  rw [show 9*(1+2^32*q)-1=8+2^32*(9*q) by omega,
      show (1+2^32*q)-10= -9+2^32*q by omega,l,r]; omega

theorem control (q R : Int) (entry : 3^17*q+2=2^6*R-1) :
    run 6 (3^17*q+2)=729*R-1 ∧ run 6 (3^4*(3^17*q)-7)=729*R-35 := by
  exact align (3^17) 2 (-7) q R 4 6 entry (by decide)

end SignedShadowAlignment
