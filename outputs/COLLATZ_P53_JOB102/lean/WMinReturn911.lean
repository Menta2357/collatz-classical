import Lean
namespace WMinReturn911
def F (n : Nat) : Nat := if n%2=0 then n/2 else (3*n+1)/2
def iter : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => iter k (F n)
theorem p0 (t : Nat) : F (1151+1536*t)=1727+2304*t := by
  unfold F
  have P : (1151+1536*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem p1 (t : Nat) : F (1727+2304*t)=2591+3456*t := by
  unfold F
  have P : (1727+2304*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem p2 (t : Nat) : F (2591+3456*t)=3887+5184*t := by
  unfold F
  have P : (2591+3456*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem p3 (t : Nat) : F (3887+5184*t)=5831+7776*t := by
  unfold F
  have P : (3887+5184*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem p4 (t : Nat) : F (5831+7776*t)=8747+11664*t := by
  unfold F
  have P : (5831+7776*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem p5 (t : Nat) : F (8747+11664*t)=13121+17496*t := by
  unfold F
  have P : (8747+11664*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem p6 (t : Nat) : F (13121+17496*t)=19682+26244*t := by
  unfold F
  have P : (13121+17496*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem p7 (t : Nat) : F (19682+26244*t)=9841+13122*t := by
  unfold F
  have P : (19682+26244*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem p8 (t : Nat) : F (9841+13122*t)=14762+19683*t := by
  unfold F
  have P : (9841+13122*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem ppath (t : Nat) : iter 9 (1151+1536*t)=14762+19683*t := by
  simp only [iter,p0,p1,p2,p3,p4,p5,p6,p7,p8]
theorem q0 (t : Nat) : F (1535+2048*t)=2303+3072*t := by
  unfold F
  have P : (1535+2048*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem q1 (t : Nat) : F (2303+3072*t)=3455+4608*t := by
  unfold F
  have P : (2303+3072*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem q2 (t : Nat) : F (3455+4608*t)=5183+6912*t := by
  unfold F
  have P : (3455+4608*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem q3 (t : Nat) : F (5183+6912*t)=7775+10368*t := by
  unfold F
  have P : (5183+6912*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem q4 (t : Nat) : F (7775+10368*t)=11663+15552*t := by
  unfold F
  have P : (7775+10368*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem q5 (t : Nat) : F (11663+15552*t)=17495+23328*t := by
  unfold F
  have P : (11663+15552*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem q6 (t : Nat) : F (17495+23328*t)=26243+34992*t := by
  unfold F
  have P : (17495+23328*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem q7 (t : Nat) : F (26243+34992*t)=39365+52488*t := by
  unfold F
  have P : (26243+34992*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem q8 (t : Nat) : F (39365+52488*t)=59048+78732*t := by
  unfold F
  have P : (39365+52488*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem q9 (t : Nat) : F (59048+78732*t)=29524+39366*t := by
  unfold F
  have P : (59048+78732*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem q10 (t : Nat) : F (29524+39366*t)=14762+19683*t := by
  unfold F
  have P : (29524+39366*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem qpath (t : Nat) : iter 11 (1535+2048*t)=14762+19683*t := by
  simp only [iter,q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10]
theorem meet (t : Nat) : iter 9 (1151+1536*t)=iter 11 (1535+2048*t) := by
  rw [ppath,qpath]
theorem budget (w s : Nat) (wp : 0<w) (B : 35*(32*w)≤s) :
    0<24*w-1 ∧ 81*((24*w-1)+1)≤2*s := by omega
end WMinReturn911
