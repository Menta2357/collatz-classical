import MinYNeighborHeight
namespace MinYNeighborSecondHeight
open MinYWeight1075 MinYNeighborTransition MinYNeighborHeight
def Offset (C : Nat → Prop) (n : Nat) : Prop := C (2+3*n) → C (1+n)
def Terminal (d : Nat) : Prop := d%64=2 ∨ d%64=14 ∨ d%64=18 ∨ d%64=22 ∨ d%64=34 ∨ d%64=50 ∨ d%64=54
theorem terminal2L (t : Nat) : iter 6 (8+192*t)=2+27*t := by
  have S0 : F (8+192*t)=4+96*t := by unfold F; rw [if_pos (by omega)]; omega
  have S1 : F (4+96*t)=2+48*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (2+48*t)=1+24*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (1+24*t)=2+36*t := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (2+36*t)=1+18*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (1+18*t)=2+27*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]
theorem terminal2R (t : Nat) : iter 6 (3+64*t)=2+27*t := by
  have S0 : F (3+64*t)=5+96*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (5+96*t)=8+144*t := by unfold F; rw [if_neg (by omega)]; omega
  have S2 : F (8+144*t)=4+72*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (4+72*t)=2+36*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (2+36*t)=1+18*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (1+18*t)=2+27*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]
theorem term2 (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (t : Nat) :
    Offset C (2+64*t) := by
  unfold Offset
  rw [←shift C I 6 (2+3*(2+64*t)),←shift C I 6 (1+(2+64*t)),
      show 2+3*(2+64*t)=8+192*t by omega,
      show 1+(2+64*t)=3+64*t by omega,terminal2L,terminal2R]
  exact id
theorem terminal14L (t : Nat) : iter 6 (44+192*t)=20+81*t := by
  have S0 : F (44+192*t)=22+96*t := by unfold F; rw [if_pos (by omega)]; omega
  have S1 : F (22+96*t)=11+48*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (11+48*t)=17+72*t := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (17+72*t)=26+108*t := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (26+108*t)=13+54*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (13+54*t)=20+81*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]
theorem terminal14R (t : Nat) : iter 6 (15+64*t)=20+81*t := by
  have S0 : F (15+64*t)=23+96*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (23+96*t)=35+144*t := by unfold F; rw [if_neg (by omega)]; omega
  have S2 : F (35+144*t)=53+216*t := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (53+216*t)=80+324*t := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (80+324*t)=40+162*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (40+162*t)=20+81*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]
theorem term14 (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (t : Nat) :
    Offset C (14+64*t) := by
  unfold Offset
  rw [←shift C I 6 (2+3*(14+64*t)),←shift C I 6 (1+(14+64*t)),
      show 2+3*(14+64*t)=44+192*t by omega,
      show 1+(14+64*t)=15+64*t by omega,terminal14L,terminal14R]
  exact id
theorem terminal18L (t : Nat) : iter 6 (56+192*t)=26+81*t := by
  have S0 : F (56+192*t)=28+96*t := by unfold F; rw [if_pos (by omega)]; omega
  have S1 : F (28+96*t)=14+48*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (14+48*t)=7+24*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (7+24*t)=11+36*t := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (11+36*t)=17+54*t := by unfold F; rw [if_neg (by omega)]; omega
  have S5 : F (17+54*t)=26+81*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]
theorem terminal18R (t : Nat) : iter 6 (19+64*t)=26+81*t := by
  have S0 : F (19+64*t)=29+96*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (29+96*t)=44+144*t := by unfold F; rw [if_neg (by omega)]; omega
  have S2 : F (44+144*t)=22+72*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (22+72*t)=11+36*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (11+36*t)=17+54*t := by unfold F; rw [if_neg (by omega)]; omega
  have S5 : F (17+54*t)=26+81*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]
theorem term18 (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (t : Nat) :
    Offset C (18+64*t) := by
  unfold Offset
  rw [←shift C I 6 (2+3*(18+64*t)),←shift C I 6 (1+(18+64*t)),
      show 2+3*(18+64*t)=56+192*t by omega,
      show 1+(18+64*t)=19+64*t by omega,terminal18L,terminal18R]
  exact id
theorem terminal22L (t : Nat) : iter 6 (68+192*t)=10+27*t := by
  have S0 : F (68+192*t)=34+96*t := by unfold F; rw [if_pos (by omega)]; omega
  have S1 : F (34+96*t)=17+48*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (17+48*t)=26+72*t := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (26+72*t)=13+36*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (13+36*t)=20+54*t := by unfold F; rw [if_neg (by omega)]; omega
  have S5 : F (20+54*t)=10+27*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]
theorem terminal22R (t : Nat) : iter 6 (23+64*t)=10+27*t := by
  have S0 : F (23+64*t)=35+96*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (35+96*t)=53+144*t := by unfold F; rw [if_neg (by omega)]; omega
  have S2 : F (53+144*t)=80+216*t := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (80+216*t)=40+108*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (40+108*t)=20+54*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (20+54*t)=10+27*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]
theorem term22 (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (t : Nat) :
    Offset C (22+64*t) := by
  unfold Offset
  rw [←shift C I 6 (2+3*(22+64*t)),←shift C I 6 (1+(22+64*t)),
      show 2+3*(22+64*t)=68+192*t by omega,
      show 1+(22+64*t)=23+64*t by omega,terminal22L,terminal22R]
  exact id
theorem terminal34L (t : Nat) : iter 6 (104+192*t)=5+9*t := by
  have S0 : F (104+192*t)=52+96*t := by unfold F; rw [if_pos (by omega)]; omega
  have S1 : F (52+96*t)=26+48*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (26+48*t)=13+24*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (13+24*t)=20+36*t := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (20+36*t)=10+18*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (10+18*t)=5+9*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]
theorem terminal34R (t : Nat) : iter 6 (35+64*t)=5+9*t := by
  have S0 : F (35+64*t)=53+96*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (53+96*t)=80+144*t := by unfold F; rw [if_neg (by omega)]; omega
  have S2 : F (80+144*t)=40+72*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (40+72*t)=20+36*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (20+36*t)=10+18*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (10+18*t)=5+9*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]
theorem term34 (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (t : Nat) :
    Offset C (34+64*t) := by
  unfold Offset
  rw [←shift C I 6 (2+3*(34+64*t)),←shift C I 6 (1+(34+64*t)),
      show 2+3*(34+64*t)=104+192*t by omega,
      show 1+(34+64*t)=35+64*t by omega,terminal34L,terminal34R]
  exact id
theorem terminal50L (t : Nat) : iter 6 (152+192*t)=22+27*t := by
  have S0 : F (152+192*t)=76+96*t := by unfold F; rw [if_pos (by omega)]; omega
  have S1 : F (76+96*t)=38+48*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (38+48*t)=19+24*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (19+24*t)=29+36*t := by unfold F; rw [if_neg (by omega)]; omega
  have S4 : F (29+36*t)=44+54*t := by unfold F; rw [if_neg (by omega)]; omega
  have S5 : F (44+54*t)=22+27*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]
theorem terminal50R (t : Nat) : iter 6 (51+64*t)=22+27*t := by
  have S0 : F (51+64*t)=77+96*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (77+96*t)=116+144*t := by unfold F; rw [if_neg (by omega)]; omega
  have S2 : F (116+144*t)=58+72*t := by unfold F; rw [if_pos (by omega)]; omega
  have S3 : F (58+72*t)=29+36*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (29+36*t)=44+54*t := by unfold F; rw [if_neg (by omega)]; omega
  have S5 : F (44+54*t)=22+27*t := by unfold F; rw [if_pos (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]
theorem term50 (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (t : Nat) :
    Offset C (50+64*t) := by
  unfold Offset
  rw [←shift C I 6 (2+3*(50+64*t)),←shift C I 6 (1+(50+64*t)),
      show 2+3*(50+64*t)=152+192*t by omega,
      show 1+(50+64*t)=51+64*t by omega,terminal50L,terminal50R]
  exact id
theorem terminal54L (t : Nat) : iter 6 (164+192*t)=71+81*t := by
  have S0 : F (164+192*t)=82+96*t := by unfold F; rw [if_pos (by omega)]; omega
  have S1 : F (82+96*t)=41+48*t := by unfold F; rw [if_pos (by omega)]; omega
  have S2 : F (41+48*t)=62+72*t := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (62+72*t)=31+36*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (31+36*t)=47+54*t := by unfold F; rw [if_neg (by omega)]; omega
  have S5 : F (47+54*t)=71+81*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]
theorem terminal54R (t : Nat) : iter 6 (55+64*t)=71+81*t := by
  have S0 : F (55+64*t)=83+96*t := by unfold F; rw [if_neg (by omega)]; omega
  have S1 : F (83+96*t)=125+144*t := by unfold F; rw [if_neg (by omega)]; omega
  have S2 : F (125+144*t)=188+216*t := by unfold F; rw [if_neg (by omega)]; omega
  have S3 : F (188+216*t)=94+108*t := by unfold F; rw [if_pos (by omega)]; omega
  have S4 : F (94+108*t)=47+54*t := by unfold F; rw [if_pos (by omega)]; omega
  have S5 : F (47+54*t)=71+81*t := by unfold F; rw [if_neg (by omega)]; omega
  simp only [iter,S0,S1,S2,S3,S4,S5]
theorem term54 (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (t : Nat) :
    Offset C (54+64*t) := by
  unfold Offset
  rw [←shift C I 6 (2+3*(54+64*t)),←shift C I 6 (1+(54+64*t)),
      show 2+3*(54+64*t)=164+192*t by omega,
      show 1+(54+64*t)=55+64*t by omega,terminal54L,terminal54R]
  exact id
theorem terminal (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (d : Nat) (H : Terminal d) : Offset C d := by
  rcases H with h|h|h|h|h|h|h
  · rw [show d=2+64*(d/64) by omega]
    exact term2 C I (d/64)
  · rw [show d=14+64*(d/64) by omega]
    exact term14 C I (d/64)
  · rw [show d=18+64*(d/64) by omega]
    exact term18 C I (d/64)
  · rw [show d=22+64*(d/64) by omega]
    exact term22 C I (d/64)
  · rw [show d=34+64*(d/64) by omega]
    exact term34 C I (d/64)
  · rw [show d=50+64*(d/64) by omega]
    exact term50 C I (d/64)
  · rw [show d=54+64*(d/64) by omega]
    exact term54 C I (d/64)

theorem offsetStep (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (x : Nat) :
    Offset C (4*x) ↔ Offset C (3*x) := by
  have E : F (2+3*(4*x))=1+6*x := by unfold F; rw [if_pos (by omega)]; omega
  have G : F (1+6*x)=2+9*x := by unfold F; rw [if_neg (by omega)]; omega
  have L : F (1+4*x)=2+6*x := by unfold F; rw [if_neg (by omega)]; omega
  have R : F (2+6*x)=1+3*x := by unfold F; rw [if_pos (by omega)]; omega
  unfold Offset
  rw [←I (2+3*(4*x)),E,←I (1+6*x),G,←I (1+4*x),L,←I (2+6*x),R]
  rw [show 2+3*(3*x)=2+9*x by omega]
theorem offsetHeight (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (h v : Nat) :
    Offset C (4^h*v) ↔ Offset C (3^h*v) := by
  induction h generalizing v with
  | zero => simp
  | succ h ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    have K := offsetStep C I (4^h*v)
    have H := ih (3*v)
    rw [show 3*(4^h*v)=4^h*(3*v) by ac_rfl] at K
    rw [show 3^(h+1)*v=3^h*(3*v) by rw [Nat.pow_succ,Nat.mul_assoc]]
    exact K.trans H
theorem bridge (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (s h d : Nat)
    (E : 1+3*s=4^h*d) (H : Terminal (3^h*d)) :
    C (9*(2+4*s)+2) → C (2+4*s) := by
  have K := (offsetHeight C I h d).mpr (terminal C I _ H)
  rw [←E] at K
  unfold Offset at K
  have A : F (9*(2+4*s)+2)=10+18*s := by unfold F; rw [if_pos (by omega)]; omega
  have B : F (10+18*s)=5+9*s := by unfold F; rw [if_pos (by omega)]; omega
  have P : F (2+4*s)=1+2*s := by unfold F; rw [if_pos (by omega)]; omega
  have Q : F (1+2*s)=2+3*s := by unfold F; rw [if_neg (by omega)]; omega
  rw [←I (9*(2+4*s)+2),A,←I (10+18*s),B,←I (2+4*s),P,←I (1+2*s),Q]
  rw [show 2+3*(1+3*s)=5+9*s by omega,show 1+(1+3*s)=2+3*s by omega] at K
  exact K
theorem closeEven (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (s h d : Nat)
    (E : 1+3*s=4^h*d) (H : Terminal (3^h*d)) :
    Neighbor C (8*(2+4*s)) := by
  have K := bridge C I s h d E H
  have L : F (8*(2+4*s)+1)=12*(2+4*s)+2 := by unfold F; rw [if_neg (by omega)]; omega
  have A : F (12*(2+4*s)+2)=6*(2+4*s)+1 := by unfold F; rw [if_pos (by omega)]; omega
  have B : F (6*(2+4*s)+1)=9*(2+4*s)+2 := by unfold F; rw [if_neg (by omega)]; omega
  have P : F (8*(2+4*s))=4*(2+4*s) := by unfold F; rw [if_pos (by omega)]; omega
  have Q : F (4*(2+4*s))=2*(2+4*s) := by unfold F; rw [if_pos (by omega)]; omega
  have R : F (2*(2+4*s))=2+4*s := by unfold F; rw [if_pos (by omega)]; omega
  unfold Neighbor
  rw [←I (8*(2+4*s)+1),L,←I (12*(2+4*s)+2),A,←I (6*(2+4*s)+1),B,
      ←I (8*(2+4*s)),P,←I (4*(2+4*s)),Q,←I (2*(2+4*s)),R]
  exact K
theorem secondHeight (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (h v s l d : Nat)
    (V : 0<v) (E : 1+3^h*v=8*(2+4*s)) (Q : 1+3*s=4^l*d) (H : Terminal (3^l*d)) :
    Neighbor C (1+4^h*v) := by
  apply (run C I h v V).mpr
  rw [E]
  exact closeEven C I s l d Q H
end MinYNeighborSecondHeight
