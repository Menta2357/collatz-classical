import WMinReturn911
namespace WMinReturn911Bridge
open WMinReturn911
theorem iterC (C : Nat → Prop) (inv : ∀ n, C (F n) ↔ C n) (k n : Nat) :
    C (iter k n) ↔ C n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact (ih (F n)).trans (inv n)
theorem high (C : Nat → Prop) (inv : ∀ n, C (F n) ↔ C n) (s t : Nat)
    (B : 35*(32*(48+64*t))≤s)
    (region : ∀ n, 0<n → 81*(n+1)≤2*s → C n) :
    C (1535+2048*t) := by
  have P := budget (48+64*t) s (by omega) B
  have G := region (24*(48+64*t)-1) P.1 P.2
  have P0 : 24*(48+64*t)-1=1151+1536*t := by omega
  rw [P0] at G
  have H := (iterC C inv 9 (1151+1536*t)).mpr G
  rw [meet t] at H
  exact (iterC C inv 11 (1535+2048*t)).mp H
theorem s6629p0 (t : Nat) : F (18879+23328*t)=28319+34992*t := by
  unfold F
  have P : (18879+23328*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s6629p1 (t : Nat) : F (28319+34992*t)=42479+52488*t := by
  unfold F
  have P : (28319+34992*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s6629p2 (t : Nat) : F (42479+52488*t)=63719+78732*t := by
  unfold F
  have P : (42479+52488*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s6629p3 (t : Nat) : F (63719+78732*t)=95579+118098*t := by
  unfold F
  have P : (63719+78732*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s6629p4 (t : Nat) : F (95579+118098*t)=143369+177147*t := by
  unfold F
  have P : (95579+118098*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s6629ppath (t : Nat) : iter 5 (18879+23328*t)=143369+177147*t := by
  simp only [iter,s6629p0,s6629p1,s6629p2,s6629p3,s6629p4]
theorem s6629q0 (t : Nat) : F (179003+221184*t)=268505+331776*t := by
  unfold F
  have P : (179003+221184*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s6629q1 (t : Nat) : F (268505+331776*t)=402758+497664*t := by
  unfold F
  have P : (268505+331776*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s6629q2 (t : Nat) : F (402758+497664*t)=201379+248832*t := by
  unfold F
  have P : (402758+497664*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem s6629q3 (t : Nat) : F (201379+248832*t)=302069+373248*t := by
  unfold F
  have P : (201379+248832*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s6629q4 (t : Nat) : F (302069+373248*t)=453104+559872*t := by
  unfold F
  have P : (302069+373248*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s6629q5 (t : Nat) : F (453104+559872*t)=226552+279936*t := by
  unfold F
  have P : (453104+559872*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem s6629q6 (t : Nat) : F (226552+279936*t)=113276+139968*t := by
  unfold F
  have P : (226552+279936*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem s6629q7 (t : Nat) : F (113276+139968*t)=56638+69984*t := by
  unfold F
  have P : (113276+139968*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem s6629q8 (t : Nat) : F (56638+69984*t)=28319+34992*t := by
  unfold F
  have P : (56638+69984*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem s6629q9 (t : Nat) : F (28319+34992*t)=42479+52488*t := by
  unfold F
  have P : (28319+34992*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s6629q10 (t : Nat) : F (42479+52488*t)=63719+78732*t := by
  unfold F
  have P : (42479+52488*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s6629q11 (t : Nat) : F (63719+78732*t)=95579+118098*t := by
  unfold F
  have P : (63719+78732*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s6629q12 (t : Nat) : F (95579+118098*t)=143369+177147*t := by
  unfold F
  have P : (95579+118098*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s6629qpath (t : Nat) : iter 13 (179003+221184*t)=143369+177147*t := by
  simp only [iter,s6629q0,s6629q1,s6629q2,s6629q3,s6629q4,s6629q5,s6629q6,s6629q7,s6629q8,s6629q9,s6629q10,s6629q11,s6629q12]
theorem meet6629 (u : Nat) : iter 5 (18879+23328*u)=iter 13 (179003+221184*u) := by
  rw [s6629ppath,s6629qpath]
theorem close6629_114 (C : Nat → Prop) (inv : ∀ n, C (F n) ↔ C n) (z : Nat)
    (region : ∀ n, 0<n → 81*(n+1)≤2*(4*(25393979+42467328*z)) → C n) :
    C (25393979+42467328*z) := by
  have G := high C inv (4*(25393979+42467328*z)) (1307+2187*z) (by omega) region
  have E : 1535+2048*(1307+2187*z)=18879+23328*(114+192*z) := by omega
  rw [E] at G
  have H := (iterC C inv 5 (18879+23328*(114+192*z))).mpr G
  rw [meet6629] at H
  have J := (iterC C inv 13 (179003+221184*(114+192*z))).mp H
  have K : 179003+221184*(114+192*z)=25393979+42467328*z := by omega
  rwa [K] at J
theorem close6629_178 (C : Nat → Prop) (inv : ∀ n, C (F n) ↔ C n) (z : Nat)
    (region : ∀ n, 0<n → 81*(n+1)≤2*(4*(39549755+42467328*z)) → C n) :
    C (39549755+42467328*z) := by
  have G := high C inv (4*(39549755+42467328*z)) (2036+2187*z) (by omega) region
  have E : 1535+2048*(2036+2187*z)=18879+23328*(178+192*z) := by omega
  rw [E] at G
  have H := (iterC C inv 5 (18879+23328*(178+192*z))).mpr G
  rw [meet6629] at H
  have J := (iterC C inv 13 (179003+221184*(178+192*z))).mp H
  have K : 179003+221184*(178+192*z)=39549755+42467328*z := by omega
  rwa [K] at J
theorem s1109p0 (t : Nat) : F (351+2592*t)=527+3888*t := by
  unfold F
  have P : (351+2592*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s1109p1 (t : Nat) : F (527+3888*t)=791+5832*t := by
  unfold F
  have P : (527+3888*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s1109p2 (t : Nat) : F (791+5832*t)=1187+8748*t := by
  unfold F
  have P : (791+5832*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s1109p3 (t : Nat) : F (1187+8748*t)=1781+13122*t := by
  unfold F
  have P : (1187+8748*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s1109p4 (t : Nat) : F (1781+13122*t)=2672+19683*t := by
  unfold F
  have P : (1781+13122*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s1109ppath (t : Nat) : iter 5 (351+2592*t)=2672+19683*t := by
  simp only [iter,s1109p0,s1109p1,s1109p2,s1109p3,s1109p4]
theorem s1109q0 (t : Nat) : F (3329+24576*t)=4994+36864*t := by
  unfold F
  have P : (3329+24576*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s1109q1 (t : Nat) : F (4994+36864*t)=2497+18432*t := by
  unfold F
  have P : (4994+36864*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem s1109q2 (t : Nat) : F (2497+18432*t)=3746+27648*t := by
  unfold F
  have P : (2497+18432*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s1109q3 (t : Nat) : F (3746+27648*t)=1873+13824*t := by
  unfold F
  have P : (3746+27648*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem s1109q4 (t : Nat) : F (1873+13824*t)=2810+20736*t := by
  unfold F
  have P : (1873+13824*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s1109q5 (t : Nat) : F (2810+20736*t)=1405+10368*t := by
  unfold F
  have P : (2810+20736*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem s1109q6 (t : Nat) : F (1405+10368*t)=2108+15552*t := by
  unfold F
  have P : (1405+10368*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s1109q7 (t : Nat) : F (2108+15552*t)=1054+7776*t := by
  unfold F
  have P : (2108+15552*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem s1109q8 (t : Nat) : F (1054+7776*t)=527+3888*t := by
  unfold F
  have P : (1054+7776*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem s1109q9 (t : Nat) : F (527+3888*t)=791+5832*t := by
  unfold F
  have P : (527+3888*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s1109q10 (t : Nat) : F (791+5832*t)=1187+8748*t := by
  unfold F
  have P : (791+5832*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s1109q11 (t : Nat) : F (1187+8748*t)=1781+13122*t := by
  unfold F
  have P : (1187+8748*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s1109q12 (t : Nat) : F (1781+13122*t)=2672+19683*t := by
  unfold F
  have P : (1781+13122*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s1109qpath (t : Nat) : iter 13 (3329+24576*t)=2672+19683*t := by
  simp only [iter,s1109q0,s1109q1,s1109q2,s1109q3,s1109q4,s1109q5,s1109q6,s1109q7,s1109q8,s1109q9,s1109q10,s1109q11,s1109q12]
theorem meet1109 (u : Nat) : iter 5 (351+2592*u)=iter 13 (3329+24576*u) := by
  rw [s1109ppath,s1109qpath]
theorem close1109_21 (C : Nat → Prop) (inv : ∀ n, C (F n) ↔ C n) (z : Nat)
    (region : ∀ n, 0<n → 81*(n+1)≤2*(4*(519425+4718592*z)) → C n) :
    C (519425+4718592*z) := by
  have G := high C inv (4*(519425+4718592*z)) (26+243*z) (by omega) region
  have E : 1535+2048*(26+243*z)=351+2592*(21+192*z) := by omega
  rw [E] at G
  have H := (iterC C inv 5 (351+2592*(21+192*z))).mpr G
  rw [meet1109] at H
  have J := (iterC C inv 13 (3329+24576*(21+192*z))).mp H
  have K : 3329+24576*(21+192*z)=519425+4718592*z := by omega
  rwa [K] at J
theorem close1109_85 (C : Nat → Prop) (inv : ∀ n, C (F n) ↔ C n) (z : Nat)
    (region : ∀ n, 0<n → 81*(n+1)≤2*(4*(2092289+4718592*z)) → C n) :
    C (2092289+4718592*z) := by
  have G := high C inv (4*(2092289+4718592*z)) (107+243*z) (by omega) region
  have E : 1535+2048*(107+243*z)=351+2592*(85+192*z) := by omega
  rw [E] at G
  have H := (iterC C inv 5 (351+2592*(85+192*z))).mpr G
  rw [meet1109] at H
  have J := (iterC C inv 13 (3329+24576*(85+192*z))).mp H
  have K : 3329+24576*(85+192*z)=2092289+4718592*z := by omega
  rwa [K] at J
theorem s4751p0 (t : Nat) : F (1503+2592*t)=2255+3888*t := by
  unfold F
  have P : (1503+2592*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s4751p1 (t : Nat) : F (2255+3888*t)=3383+5832*t := by
  unfold F
  have P : (2255+3888*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s4751p2 (t : Nat) : F (3383+5832*t)=5075+8748*t := by
  unfold F
  have P : (3383+5832*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s4751p3 (t : Nat) : F (5075+8748*t)=7613+13122*t := by
  unfold F
  have P : (5075+8748*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s4751p4 (t : Nat) : F (7613+13122*t)=11420+19683*t := by
  unfold F
  have P : (7613+13122*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s4751ppath (t : Nat) : iter 5 (1503+2592*t)=11420+19683*t := by
  simp only [iter,s4751p0,s4751p1,s4751p2,s4751p3,s4751p4]
theorem s4751q0 (t : Nat) : F (14255+24576*t)=21383+36864*t := by
  unfold F
  have P : (14255+24576*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s4751q1 (t : Nat) : F (21383+36864*t)=32075+55296*t := by
  unfold F
  have P : (21383+36864*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s4751q2 (t : Nat) : F (32075+55296*t)=48113+82944*t := by
  unfold F
  have P : (32075+55296*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s4751q3 (t : Nat) : F (48113+82944*t)=72170+124416*t := by
  unfold F
  have P : (48113+82944*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s4751q4 (t : Nat) : F (72170+124416*t)=36085+62208*t := by
  unfold F
  have P : (72170+124416*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem s4751q5 (t : Nat) : F (36085+62208*t)=54128+93312*t := by
  unfold F
  have P : (36085+62208*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s4751q6 (t : Nat) : F (54128+93312*t)=27064+46656*t := by
  unfold F
  have P : (54128+93312*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem s4751q7 (t : Nat) : F (27064+46656*t)=13532+23328*t := by
  unfold F
  have P : (27064+46656*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem s4751q8 (t : Nat) : F (13532+23328*t)=6766+11664*t := by
  unfold F
  have P : (13532+23328*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem s4751q9 (t : Nat) : F (6766+11664*t)=3383+5832*t := by
  unfold F
  have P : (6766+11664*t)%2 = 0 := by omega
  rw [if_pos P]
  omega
theorem s4751q10 (t : Nat) : F (3383+5832*t)=5075+8748*t := by
  unfold F
  have P : (3383+5832*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s4751q11 (t : Nat) : F (5075+8748*t)=7613+13122*t := by
  unfold F
  have P : (5075+8748*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s4751q12 (t : Nat) : F (7613+13122*t)=11420+19683*t := by
  unfold F
  have P : (7613+13122*t)%2 ≠ 0 := by omega
  rw [if_neg P]
  omega
theorem s4751qpath (t : Nat) : iter 13 (14255+24576*t)=11420+19683*t := by
  simp only [iter,s4751q0,s4751q1,s4751q2,s4751q3,s4751q4,s4751q5,s4751q6,s4751q7,s4751q8,s4751q9,s4751q10,s4751q11,s4751q12]
theorem meet4751 (u : Nat) : iter 5 (1503+2592*u)=iter 13 (14255+24576*u) := by
  rw [s4751ppath,s4751qpath]
theorem close4751_49 (C : Nat → Prop) (inv : ∀ n, C (F n) ↔ C n) (z : Nat)
    (region : ∀ n, 0<n → 81*(n+1)≤2*(4*(1218479+4718592*z)) → C n) :
    C (1218479+4718592*z) := by
  have G := high C inv (4*(1218479+4718592*z)) (62+243*z) (by omega) region
  have E : 1535+2048*(62+243*z)=1503+2592*(49+192*z) := by omega
  rw [E] at G
  have H := (iterC C inv 5 (1503+2592*(49+192*z))).mpr G
  rw [meet4751] at H
  have J := (iterC C inv 13 (14255+24576*(49+192*z))).mp H
  have K : 14255+24576*(49+192*z)=1218479+4718592*z := by omega
  rwa [K] at J
theorem close4751_177 (C : Nat → Prop) (inv : ∀ n, C (F n) ↔ C n) (z : Nat)
    (region : ∀ n, 0<n → 81*(n+1)≤2*(4*(4364207+4718592*z)) → C n) :
    C (4364207+4718592*z) := by
  have G := high C inv (4*(4364207+4718592*z)) (224+243*z) (by omega) region
  have E : 1535+2048*(224+243*z)=1503+2592*(177+192*z) := by omega
  rw [E] at G
  have H := (iterC C inv 5 (1503+2592*(177+192*z))).mpr G
  rw [meet4751] at H
  have J := (iterC C inv 13 (14255+24576*(177+192*z))).mp H
  have K : 14255+24576*(177+192*z)=4364207+4718592*z := by omega
  rwa [K] at J
end WMinReturn911Bridge
