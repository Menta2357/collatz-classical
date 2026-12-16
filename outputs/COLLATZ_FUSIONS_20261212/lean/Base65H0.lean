import Base65Nexo

namespace Base65H0
open Nexo701 TernaryBridge

def seed (t : Nat) := Base65Nexo.seed (16*t)
def J (t : Nat) := Base65Nexo.pivot (16*t)
def L (t : Nat) := 871895+43046721*t

-- The clock, odd count, and additive term are kept for each origin separately.
def Book (x z n o B : Nat) : Prop :=
  run n x = z ∧ 2^n*z = 3^o*x+B

private theorem run_add (a b n : Nat) : run (a+b) n = run b (run a n) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change F (run (a+b) n) = F (run b (run a n))
    rw [ih]

theorem Book.comp {x y z n m o p B D : Nat}
    (h : Book x y n o B) (g : Book y z m p D) :
    Book x z (n+m) (o+p) (3^p*B+2^n*D) := by
  refine ⟨by rw [run_add,h.1,g.1], ?_⟩
  calc
    2^(n+m)*z = 2^n*(2^m*z) := by rw [Nat.pow_add,Nat.mul_assoc]
    _ = 2^n*(3^p*y+D) := by rw [g.2]
    _ = 3^p*(2^n*y)+2^n*D := by rw [Nat.mul_add]; ac_rfl
    _ = 3^p*(3^o*x+B)+2^n*D := by rw [h.2]
    _ = 3^(o+p)*x+(3^p*B+2^n*D) := by rw [Nat.mul_add,Nat.pow_add]; ac_rfl

def Join (x y : Nat) : Prop :=
  ∃ z n m o p B D, Book x z n o B ∧ Book y z m p D

theorem Join.prepend {x y X Y n m o p B D : Nat}
    (hx : Book x X n o B) (hy : Book y Y m p D) (h : Join X Y) : Join x y := by
  obtain ⟨z,i,j,k,l,U,V,hl,hr⟩ := h
  exact ⟨z,n+i,m+j,o+k,p+l,3^k*B+2^n*U,3^l*D+2^m*V,hx.comp hl,hy.comp hr⟩

private theorem along {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (k n : Nat) :
    C n ↔ C (run k n) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact ih.trans (stable _)

theorem Join.transfer {x y : Nat} {C : Nat → Prop}
    (join : Join x y) (stable : ∀ n, C n ↔ C (F n)) : C y → C x := by
  obtain ⟨z,n,m,o,p,B,D,hx,hy⟩ := join
  intro cy
  have cz := (along stable m y).mp cy
  rw [hy.1] at cz
  apply (along stable n x).mpr
  rw [hx.1]
  exact cz

-- OOEE
private theorem localLeft (t : Nat) : Book (J t) (L t) 4 2 5 := by
  constructor
  · have s0 : run 0 (J t) = 1550035+76527504*t := by unfold run J Base65Nexo.pivot; omega
    have s1 : run 1 (J t) = 2325053+114791256*t := by
      change F (run 0 (J t)) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (J t) = 3487580+172186884*t := by
      change F (run 1 (J t)) = _
      rw [s1]
      unfold F
      split <;> omega
    have s3 : run 3 (J t) = 1743790+86093442*t := by
      change F (run 2 (J t)) = _
      rw [s2]
      unfold F
      split <;> omega
    have s4 : run 4 (J t) = 871895+43046721*t := by
      change F (run 3 (J t)) = _
      rw [s3]
      unfold F
      split <;> omega
    rw [s4]
    unfold L
    omega
  · unfold J Base65Nexo.pivot L
    omega

-- OEEO
private theorem localRight (t : Nat) : Book (9*J t+2) (9*L t-1) 4 2 11 := by
  constructor
  · have s0 : run 0 (9*J t+2) = 13950317+688747536*t := by unfold run J Base65Nexo.pivot; omega
    have s1 : run 1 (9*J t+2) = 20925476+1033121304*t := by
      change F (run 0 (9*J t+2)) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (9*J t+2) = 10462738+516560652*t := by
      change F (run 1 (9*J t+2)) = _
      rw [s1]
      unfold F
      split <;> omega
    have s3 : run 3 (9*J t+2) = 5231369+258280326*t := by
      change F (run 2 (9*J t+2)) = _
      rw [s2]
      unfold F
      split <;> omega
    have s4 : run 4 (9*J t+2) = 7847054+387420489*t := by
      change F (run 3 (9*J t+2)) = _
      rw [s3]
      unfold F
      split <;> omega
    rw [s4]
    unfold L
    omega
  · unfold J Base65Nexo.pivot L
    omega

-- OEOOEOOEOOEEE
private theorem historyLeft (t : Nat) : Book (Y (seed t)) (J t) 13 7 5069 := by
  constructor
  · have s0 : run 0 (Y (seed t)) = 5806073+286654464*t := by unfold run Y seed Base65Nexo.seed; omega
    have s1 : run 1 (Y (seed t)) = 8709110+429981696*t := by
      change F (run 0 (Y (seed t))) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (Y (seed t)) = 4354555+214990848*t := by
      change F (run 1 (Y (seed t))) = _
      rw [s1]
      unfold F
      split <;> omega
    have s3 : run 3 (Y (seed t)) = 6531833+322486272*t := by
      change F (run 2 (Y (seed t))) = _
      rw [s2]
      unfold F
      split <;> omega
    have s4 : run 4 (Y (seed t)) = 9797750+483729408*t := by
      change F (run 3 (Y (seed t))) = _
      rw [s3]
      unfold F
      split <;> omega
    have s5 : run 5 (Y (seed t)) = 4898875+241864704*t := by
      change F (run 4 (Y (seed t))) = _
      rw [s4]
      unfold F
      split <;> omega
    have s6 : run 6 (Y (seed t)) = 7348313+362797056*t := by
      change F (run 5 (Y (seed t))) = _
      rw [s5]
      unfold F
      split <;> omega
    have s7 : run 7 (Y (seed t)) = 11022470+544195584*t := by
      change F (run 6 (Y (seed t))) = _
      rw [s6]
      unfold F
      split <;> omega
    have s8 : run 8 (Y (seed t)) = 5511235+272097792*t := by
      change F (run 7 (Y (seed t))) = _
      rw [s7]
      unfold F
      split <;> omega
    have s9 : run 9 (Y (seed t)) = 8266853+408146688*t := by
      change F (run 8 (Y (seed t))) = _
      rw [s8]
      unfold F
      split <;> omega
    have s10 : run 10 (Y (seed t)) = 12400280+612220032*t := by
      change F (run 9 (Y (seed t))) = _
      rw [s9]
      unfold F
      split <;> omega
    have s11 : run 11 (Y (seed t)) = 6200140+306110016*t := by
      change F (run 10 (Y (seed t))) = _
      rw [s10]
      unfold F
      split <;> omega
    have s12 : run 12 (Y (seed t)) = 3100070+153055008*t := by
      change F (run 11 (Y (seed t))) = _
      rw [s11]
      unfold F
      split <;> omega
    have s13 : run 13 (Y (seed t)) = 1550035+76527504*t := by
      change F (run 12 (Y (seed t))) = _
      rw [s12]
      unfold F
      split <;> omega
    rw [s13]
    unfold J Base65Nexo.pivot
    omega
  · unfold Y seed Base65Nexo.seed J Base65Nexo.pivot
    omega

-- EOEOEEOOEEEOOEEEOEEEO
private theorem historyRight (t : Nat) : Book (Y (Base65Odd.shifted (seed t))) (9*J t+2) 21 8 1373470 := by
  constructor
  · have s0 : run 0 (Y (Base65Odd.shifted (seed t))) = 4459066274+220150628352*t := by unfold run Y Base65Odd.shifted seed Base65Nexo.seed; omega
    have s1 : run 1 (Y (Base65Odd.shifted (seed t))) = 2229533137+110075314176*t := by
      change F (run 0 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (Y (Base65Odd.shifted (seed t))) = 3344299706+165112971264*t := by
      change F (run 1 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s1]
      unfold F
      split <;> omega
    have s3 : run 3 (Y (Base65Odd.shifted (seed t))) = 1672149853+82556485632*t := by
      change F (run 2 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s2]
      unfold F
      split <;> omega
    have s4 : run 4 (Y (Base65Odd.shifted (seed t))) = 2508224780+123834728448*t := by
      change F (run 3 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s3]
      unfold F
      split <;> omega
    have s5 : run 5 (Y (Base65Odd.shifted (seed t))) = 1254112390+61917364224*t := by
      change F (run 4 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s4]
      unfold F
      split <;> omega
    have s6 : run 6 (Y (Base65Odd.shifted (seed t))) = 627056195+30958682112*t := by
      change F (run 5 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s5]
      unfold F
      split <;> omega
    have s7 : run 7 (Y (Base65Odd.shifted (seed t))) = 940584293+46438023168*t := by
      change F (run 6 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s6]
      unfold F
      split <;> omega
    have s8 : run 8 (Y (Base65Odd.shifted (seed t))) = 1410876440+69657034752*t := by
      change F (run 7 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s7]
      unfold F
      split <;> omega
    have s9 : run 9 (Y (Base65Odd.shifted (seed t))) = 705438220+34828517376*t := by
      change F (run 8 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s8]
      unfold F
      split <;> omega
    have s10 : run 10 (Y (Base65Odd.shifted (seed t))) = 352719110+17414258688*t := by
      change F (run 9 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s9]
      unfold F
      split <;> omega
    have s11 : run 11 (Y (Base65Odd.shifted (seed t))) = 176359555+8707129344*t := by
      change F (run 10 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s10]
      unfold F
      split <;> omega
    have s12 : run 12 (Y (Base65Odd.shifted (seed t))) = 264539333+13060694016*t := by
      change F (run 11 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s11]
      unfold F
      split <;> omega
    have s13 : run 13 (Y (Base65Odd.shifted (seed t))) = 396809000+19591041024*t := by
      change F (run 12 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s12]
      unfold F
      split <;> omega
    have s14 : run 14 (Y (Base65Odd.shifted (seed t))) = 198404500+9795520512*t := by
      change F (run 13 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s13]
      unfold F
      split <;> omega
    have s15 : run 15 (Y (Base65Odd.shifted (seed t))) = 99202250+4897760256*t := by
      change F (run 14 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s14]
      unfold F
      split <;> omega
    have s16 : run 16 (Y (Base65Odd.shifted (seed t))) = 49601125+2448880128*t := by
      change F (run 15 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s15]
      unfold F
      split <;> omega
    have s17 : run 17 (Y (Base65Odd.shifted (seed t))) = 74401688+3673320192*t := by
      change F (run 16 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s16]
      unfold F
      split <;> omega
    have s18 : run 18 (Y (Base65Odd.shifted (seed t))) = 37200844+1836660096*t := by
      change F (run 17 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s17]
      unfold F
      split <;> omega
    have s19 : run 19 (Y (Base65Odd.shifted (seed t))) = 18600422+918330048*t := by
      change F (run 18 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s18]
      unfold F
      split <;> omega
    have s20 : run 20 (Y (Base65Odd.shifted (seed t))) = 9300211+459165024*t := by
      change F (run 19 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s19]
      unfold F
      split <;> omega
    have s21 : run 21 (Y (Base65Odd.shifted (seed t))) = 13950317+688747536*t := by
      change F (run 20 (Y (Base65Odd.shifted (seed t)))) = _
      rw [s20]
      unfold F
      split <;> omega
    rw [s21]
    unfold J Base65Nexo.pivot
    omega
  · unfold Y Base65Odd.shifted seed Base65Nexo.seed J Base65Nexo.pivot
    omega

-- OEE
private theorem neighborJoinL (t : Nat) : Book (8*t+5) (3*t+2) 3 1 1 := by
  constructor
  · have s0 : run 0 (8*t+5) = 5+8*t := by unfold run ; omega
    have s1 : run 1 (8*t+5) = 8+12*t := by
      change F (run 0 (8*t+5)) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (8*t+5) = 4+6*t := by
      change F (run 1 (8*t+5)) = _
      rw [s1]
      unfold F
      split <;> omega
    have s3 : run 3 (8*t+5) = 2+3*t := by
      change F (run 2 (8*t+5)) = _
      rw [s2]
      unfold F
      split <;> omega
    rw [s3]
    omega
  · skip
    omega

-- EEO
private theorem neighborJoinR (t : Nat) : Book (8*t+4) (3*t+2) 3 1 4 := by
  constructor
  · have s0 : run 0 (8*t+4) = 4+8*t := by unfold run ; omega
    have s1 : run 1 (8*t+4) = 2+4*t := by
      change F (run 0 (8*t+4)) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (8*t+4) = 1+2*t := by
      change F (run 1 (8*t+4)) = _
      rw [s1]
      unfold F
      split <;> omega
    have s3 : run 3 (8*t+4) = 2+3*t := by
      change F (run 2 (8*t+4)) = _
      rw [s2]
      unfold F
      split <;> omega
    rw [s3]
    omega
  · skip
    omega

-- EO
private theorem neighborBankL (t : Nat) : Book (12*t+2) (9*t+2) 2 1 2 := by
  constructor
  · have s0 : run 0 (12*t+2) = 2+12*t := by unfold run ; omega
    have s1 : run 1 (12*t+2) = 1+6*t := by
      change F (run 0 (12*t+2)) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (12*t+2) = 2+9*t := by
      change F (run 1 (12*t+2)) = _
      rw [s1]
      unfold F
      split <;> omega
    rw [s2]
    omega
  · skip
    omega

-- OE
private theorem neighborBankR (t : Nat) : Book (12*t+1) (9*t+1) 2 1 1 := by
  constructor
  · have s0 : run 0 (12*t+1) = 1+12*t := by unfold run ; omega
    have s1 : run 1 (12*t+1) = 2+18*t := by
      change F (run 0 (12*t+1)) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (12*t+1) = 1+9*t := by
      change F (run 1 (12*t+1)) = _
      rw [s1]
      unfold F
      split <;> omega
    rw [s2]
    omega
  · skip
    omega

-- OEE
private theorem shortL (t : Nat) : Book (8*t+5) (3*t+2) 3 1 1 := by
  constructor
  · have s0 : run 0 (8*t+5) = 5+8*t := by unfold run ; omega
    have s1 : run 1 (8*t+5) = 8+12*t := by
      change F (run 0 (8*t+5)) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (8*t+5) = 4+6*t := by
      change F (run 1 (8*t+5)) = _
      rw [s1]
      unfold F
      split <;> omega
    have s3 : run 3 (8*t+5) = 2+3*t := by
      change F (run 2 (8*t+5)) = _
      rw [s2]
      unfold F
      split <;> omega
    rw [s3]
    omega
  · skip
    omega

-- EEO
private theorem shortR (t : Nat) : Book (9*(8*t+5)-1) (9*(3*t+2)-1) 3 1 4 := by
  constructor
  · have s0 : run 0 (9*(8*t+5)-1) = 44+72*t := by unfold run ; omega
    have s1 : run 1 (9*(8*t+5)-1) = 22+36*t := by
      change F (run 0 (9*(8*t+5)-1)) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (9*(8*t+5)-1) = 11+18*t := by
      change F (run 1 (9*(8*t+5)-1)) = _
      rw [s1]
      unfold F
      split <;> omega
    have s3 : run 3 (9*(8*t+5)-1) = 17+27*t := by
      change F (run 2 (9*(8*t+5)-1)) = _
      rw [s2]
      unfold F
      split <;> omega
    rw [s3]
    omega
  · skip
    omega

-- OOEEE
private theorem bank3L (t : Nat) : Book (32*t+3) (9*t+1) 5 2 5 := by
  constructor
  · have s0 : run 0 (32*t+3) = 3+32*t := by unfold run ; omega
    have s1 : run 1 (32*t+3) = 5+48*t := by
      change F (run 0 (32*t+3)) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (32*t+3) = 8+72*t := by
      change F (run 1 (32*t+3)) = _
      rw [s1]
      unfold F
      split <;> omega
    have s3 : run 3 (32*t+3) = 4+36*t := by
      change F (run 2 (32*t+3)) = _
      rw [s2]
      unfold F
      split <;> omega
    have s4 : run 4 (32*t+3) = 2+18*t := by
      change F (run 3 (32*t+3)) = _
      rw [s3]
      unfold F
      split <;> omega
    have s5 : run 5 (32*t+3) = 1+9*t := by
      change F (run 4 (32*t+3)) = _
      rw [s4]
      unfold F
      split <;> omega
    rw [s5]
    omega
  · skip
    omega

-- EOEEO
private theorem bank3R (t : Nat) : Book (9*(32*t+3)-1) (9*(9*t+1)-1) 5 2 22 := by
  constructor
  · have s0 : run 0 (9*(32*t+3)-1) = 26+288*t := by unfold run ; omega
    have s1 : run 1 (9*(32*t+3)-1) = 13+144*t := by
      change F (run 0 (9*(32*t+3)-1)) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (9*(32*t+3)-1) = 20+216*t := by
      change F (run 1 (9*(32*t+3)-1)) = _
      rw [s1]
      unfold F
      split <;> omega
    have s3 : run 3 (9*(32*t+3)-1) = 10+108*t := by
      change F (run 2 (9*(32*t+3)-1)) = _
      rw [s2]
      unfold F
      split <;> omega
    have s4 : run 4 (9*(32*t+3)-1) = 5+54*t := by
      change F (run 3 (9*(32*t+3)-1)) = _
      rw [s3]
      unfold F
      split <;> omega
    have s5 : run 5 (9*(32*t+3)-1) = 8+81*t := by
      change F (run 4 (9*(32*t+3)-1)) = _
      rw [s4]
      unfold F
      split <;> omega
    rw [s5]
    omega
  · skip
    omega

-- EOEOEEE
private theorem bank98L (t : Nat) : Book (128*t+98) (9*t+7) 7 2 14 := by
  constructor
  · have s0 : run 0 (128*t+98) = 98+128*t := by unfold run ; omega
    have s1 : run 1 (128*t+98) = 49+64*t := by
      change F (run 0 (128*t+98)) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (128*t+98) = 74+96*t := by
      change F (run 1 (128*t+98)) = _
      rw [s1]
      unfold F
      split <;> omega
    have s3 : run 3 (128*t+98) = 37+48*t := by
      change F (run 2 (128*t+98)) = _
      rw [s2]
      unfold F
      split <;> omega
    have s4 : run 4 (128*t+98) = 56+72*t := by
      change F (run 3 (128*t+98)) = _
      rw [s3]
      unfold F
      split <;> omega
    have s5 : run 5 (128*t+98) = 28+36*t := by
      change F (run 4 (128*t+98)) = _
      rw [s4]
      unfold F
      split <;> omega
    have s6 : run 6 (128*t+98) = 14+18*t := by
      change F (run 5 (128*t+98)) = _
      rw [s5]
      unfold F
      split <;> omega
    have s7 : run 7 (128*t+98) = 7+9*t := by
      change F (run 6 (128*t+98)) = _
      rw [s6]
      unfold F
      split <;> omega
    rw [s7]
    omega
  · skip
    omega

-- OEOEEEE
private theorem bank98R (t : Nat) : Book (9*(128*t+98)-1) (9*(9*t+7)-1) 7 2 7 := by
  constructor
  · have s0 : run 0 (9*(128*t+98)-1) = 881+1152*t := by unfold run ; omega
    have s1 : run 1 (9*(128*t+98)-1) = 1322+1728*t := by
      change F (run 0 (9*(128*t+98)-1)) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (9*(128*t+98)-1) = 661+864*t := by
      change F (run 1 (9*(128*t+98)-1)) = _
      rw [s1]
      unfold F
      split <;> omega
    have s3 : run 3 (9*(128*t+98)-1) = 992+1296*t := by
      change F (run 2 (9*(128*t+98)-1)) = _
      rw [s2]
      unfold F
      split <;> omega
    have s4 : run 4 (9*(128*t+98)-1) = 496+648*t := by
      change F (run 3 (9*(128*t+98)-1)) = _
      rw [s3]
      unfold F
      split <;> omega
    have s5 : run 5 (9*(128*t+98)-1) = 248+324*t := by
      change F (run 4 (9*(128*t+98)-1)) = _
      rw [s4]
      unfold F
      split <;> omega
    have s6 : run 6 (9*(128*t+98)-1) = 124+162*t := by
      change F (run 5 (9*(128*t+98)-1)) = _
      rw [s5]
      unfold F
      split <;> omega
    have s7 : run 7 (9*(128*t+98)-1) = 62+81*t := by
      change F (run 6 (9*(128*t+98)-1)) = _
      rw [s6]
      unfold F
      split <;> omega
    rw [s7]
    omega
  · skip
    omega

-- OEO
private theorem exit1L (t : Nat) : Book (8*t+1) (9*t+2) 3 2 7 := by
  constructor
  · have s0 : run 0 (8*t+1) = 1+8*t := by unfold run ; omega
    have s1 : run 1 (8*t+1) = 2+12*t := by
      change F (run 0 (8*t+1)) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (8*t+1) = 1+6*t := by
      change F (run 1 (8*t+1)) = _
      rw [s1]
      unfold F
      split <;> omega
    have s3 : run 3 (8*t+1) = 2+9*t := by
      change F (run 2 (8*t+1)) = _
      rw [s2]
      unfold F
      split <;> omega
    rw [s3]
    omega
  · skip
    omega

-- EEE
private theorem exit1R (t : Nat) : Book (9*(8*t+1)-1) (9*t+1) 3 0 0 := by
  constructor
  · have s0 : run 0 (9*(8*t+1)-1) = 8+72*t := by unfold run ; omega
    have s1 : run 1 (9*(8*t+1)-1) = 4+36*t := by
      change F (run 0 (9*(8*t+1)-1)) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (9*(8*t+1)-1) = 2+18*t := by
      change F (run 1 (9*(8*t+1)-1)) = _
      rw [s1]
      unfold F
      split <;> omega
    have s3 : run 3 (9*(8*t+1)-1) = 1+9*t := by
      change F (run 2 (9*(8*t+1)-1)) = _
      rw [s2]
      unfold F
      split <;> omega
    rw [s3]
    omega
  · skip
    omega

-- OOOOEE
private theorem exit15L (t : Nat) : Book (64*t+15) (81*t+20) 6 4 65 := by
  constructor
  · have s0 : run 0 (64*t+15) = 15+64*t := by unfold run ; omega
    have s1 : run 1 (64*t+15) = 23+96*t := by
      change F (run 0 (64*t+15)) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (64*t+15) = 35+144*t := by
      change F (run 1 (64*t+15)) = _
      rw [s1]
      unfold F
      split <;> omega
    have s3 : run 3 (64*t+15) = 53+216*t := by
      change F (run 2 (64*t+15)) = _
      rw [s2]
      unfold F
      split <;> omega
    have s4 : run 4 (64*t+15) = 80+324*t := by
      change F (run 3 (64*t+15)) = _
      rw [s3]
      unfold F
      split <;> omega
    have s5 : run 5 (64*t+15) = 40+162*t := by
      change F (run 4 (64*t+15)) = _
      rw [s4]
      unfold F
      split <;> omega
    have s6 : run 6 (64*t+15) = 20+81*t := by
      change F (run 5 (64*t+15)) = _
      rw [s5]
      unfold F
      split <;> omega
    rw [s6]
    omega
  · skip
    omega

-- EOOEEE
private theorem exit15R (t : Nat) : Book (9*(64*t+15)-1) (81*t+19) 6 2 10 := by
  constructor
  · have s0 : run 0 (9*(64*t+15)-1) = 134+576*t := by unfold run ; omega
    have s1 : run 1 (9*(64*t+15)-1) = 67+288*t := by
      change F (run 0 (9*(64*t+15)-1)) = _
      rw [s0]
      unfold F
      split <;> omega
    have s2 : run 2 (9*(64*t+15)-1) = 101+432*t := by
      change F (run 1 (9*(64*t+15)-1)) = _
      rw [s1]
      unfold F
      split <;> omega
    have s3 : run 3 (9*(64*t+15)-1) = 152+648*t := by
      change F (run 2 (9*(64*t+15)-1)) = _
      rw [s2]
      unfold F
      split <;> omega
    have s4 : run 4 (9*(64*t+15)-1) = 76+324*t := by
      change F (run 3 (9*(64*t+15)-1)) = _
      rw [s3]
      unfold F
      split <;> omega
    have s5 : run 5 (9*(64*t+15)-1) = 38+162*t := by
      change F (run 4 (9*(64*t+15)-1)) = _
      rw [s4]
      unfold F
      split <;> omega
    have s6 : run 6 (9*(64*t+15)-1) = 19+81*t := by
      change F (run 5 (9*(64*t+15)-1)) = _
      rw [s5]
      unfold F
      split <;> omega
    rw [s6]
    omega
  · skip
    omega

inductive NeighborGuard : Nat → Prop
  | close (a : Nat) : NeighborGuard (8*a+5)
  | bank (a : Nat) : NeighborGuard (9*a+2) → NeighborGuard (12*a+2)

theorem neighbor_books {z : Nat} (h : NeighborGuard z) : Join z (z-1) := by
  induction h with
  | close a =>
    have e : 8*a+5-1=8*a+4 := by omega
    rw [e]
    exact ⟨3*a+2,3,3,1,1,1,4,neighborJoinL a,neighborJoinR a⟩
  | bank a _ ih =>
    have e : 12*a+2-1=12*a+1 := by omega
    have e' : 9*a+2-1=9*a+1 := by omega
    rw [e'] at ih
    rw [e]
    exact Join.prepend (neighborBankL a) (neighborBankR a) ih

-- Any finite mixture of the three descending returns, followed by either exit.
inductive Guard : Nat → Prop
  | short (a : Nat) : Guard (3*a+2) → Guard (8*a+5)
  | bank3 (a : Nat) : Guard (9*a+1) → Guard (32*a+3)
  | bank98 (a : Nat) : Guard (9*a+7) → Guard (128*a+98)
  | exit1 (a : Nat) : NeighborGuard (9*a+2) → Guard (8*a+1)
  | exit15 (a : Nat) : NeighborGuard (81*a+20) → Guard (64*a+15)

theorem guarded_books {z : Nat} (h : Guard z) : Join z (9*z-1) := by
  induction h with
  | short a _ ih => exact Join.prepend (shortL a) (shortR a) ih
  | bank3 a _ ih => exact Join.prepend (bank3L a) (bank3R a) ih
  | bank98 a _ ih => exact Join.prepend (bank98L a) (bank98R a) ih
  | exit1 a h =>
    have hn := neighbor_books h
    rw [show 9*a+2-1=9*a+1 by omega] at hn
    exact Join.prepend (exit1L a) (exit1R a) hn
  | exit15 a h =>
    have hn := neighbor_books h
    rw [show 81*a+20-1=81*a+19 by omega] at hn
    exact Join.prepend (exit15L a) (exit15R a) hn

theorem pivot_books (t : Nat) (h : Guard (L t)) : Join (J t) (9*J t+2) :=
  Join.prepend (localLeft t) (localRight t) (guarded_books h)

theorem reverse_transfer {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n))
    (t : Nat) (h : Guard (L t)) : C (9*J t+2) → C (J t) :=
  (pivot_books t h).transfer stable

theorem historical_books (t : Nat) (h : Guard (L t)) :
    Join (Y (seed t)) (Y (Base65Odd.shifted (seed t))) :=
  Join.prepend (historyLeft t) (historyRight t) (pivot_books t h)

theorem class64_guard (p : Nat) : Guard (L (2+64*p)) := by
  let a := (L (2+64*p)-1)/8
  let b := (9*a+2-5)/8
  have ha : L (2+64*p)=8*a+1 := by dsimp [a,L]; omega
  have hb : 9*a+2=8*b+5 := by dsimp [a,b,L]; omega
  rw [ha]
  apply Guard.exit1
  rw [hb]
  exact NeighborGuard.close b

theorem class64_transfer {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (p : Nat) :
    C (9*J (2+64*p)+2) → C (J (2+64*p)) :=
  reverse_transfer stable _ (class64_guard p)

end Base65H0
