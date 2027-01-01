import ElevenBridges29
import EightBridges74

namespace TernaryReduction
open Nexo701 TernaryBridge
private theorem factor (p n : Nat) (hp : 1 < p) (hn : 0 < n) :
    ∃ r d, n = p^r*d ∧ ¬ p ∣ d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨k, hk⟩ := hd
      have hk0 : 0 < k := by cases k <;> simp_all
      have lt : k < n := by
        rw [hk]
        simpa using Nat.mul_lt_mul_of_pos_right hp hk0
      obtain ⟨r,d,he,hw⟩ := ih k lt hk0
      exact ⟨r+1,d,by rw [hk, he, Nat.pow_succ]; ac_rfl,hw⟩
    · exact ⟨0,n,by simp,hd⟩

private theorem unroll (k n : Nat) : run (k+1) n = run k (F n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg F ih

private theorem trace_cons (k n : Nat) : trace (k+1) n = n%2 :: trace k (F n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [trace, ih, unroll]; rfl

theorem oddPrefix (r a : Nat) (ha : 0 < a) :
    run r (2^r*a-1) = 3^r*a-1 ∧ trace r (2^r*a-1) = List.replicate r 1 := by
  induction r generalizing a with
  | zero => simp [run, trace]
  | succ r ih =>
    have pos : 0 < 2^r*a := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) ha
    have lhs : 2^(r+1)*a = 2*(2^r*a) := by rw [Nat.pow_succ]; ac_rfl
    have rhs : 2^r*(3*a) = 3*(2^r*a) := by ac_rfl
    have step : F (2^(r+1)*a-1) = 2^r*(3*a)-1 := by
      rw [lhs,rhs]; unfold F; split <;> omega
    have parity : (2^(r+1)*a-1)%2=1 := by rw [lhs]; omega
    obtain ⟨h,t⟩ := ih (3*a) (by omega)
    rw [unroll,trace_cons,step,parity,h,t]
    simp [Nat.pow_succ,Nat.mul_assoc,List.replicate_succ]

theorem cutPrefix (u r d : Nat) (hf : u+1=2^r*d) (odd : d%2=1) :
    let y := 3^(r+1)*d-1
    run r (X u) = y ∧ run r (9*u+8) = 3*y+2 ∧
    trace r (X u) = List.replicate r 1 ∧ trace r (9*u+8) = List.replicate r 1 := by
  dsimp only
  have form (k : Nat) : k*(u+1) = 2^r*(k*d) := by rw [hf]; ac_rfl
  have ex : X u = 2^r*(3*d)-1 := by rw [← form]; unfold X; omega
  have ey : 9*u+8 = 2^r*(9*d)-1 := by rw [← form]; omega
  obtain ⟨hx,tx⟩ := oddPrefix r (3*d) (by omega)
  obtain ⟨hy,ty⟩ := oddPrefix r (9*d) (by omega)
  have h3 : 3^(r+1)*d = 3^r*(3*d) := by rw [Nat.pow_succ]; ac_rfl
  have h9 : 3^r*(9*d) = 3*(3^r*(3*d)) := by change 3^r*((3*3)*d) = _; ac_rfl
  have pos : 0 < 3^r*(3*d) := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) (by omega)
  refine ⟨by rw [ex,hx,h3], ?_, by rw [ex,tx], by rw [ey,ty]⟩
  rw [ey,hy,h3,h9]
  omega

variable {C : Nat → Prop}
private theorem along (stable : ∀ n, C n ↔ C (F n)) (k n : Nat) : C n ↔ C (run k n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (stable _)

theorem cut (stable : ∀ n, C n ↔ C (F n)) (base : ∀ w, ¬3 ∣ (w+1) → P C w)
    (u : Nat) (div : 3 ∣ (u+1)) : C (X u) → C (9*u+8) := by
  obtain ⟨D,hD⟩ := div
  obtain ⟨r,a,ha,ho⟩ := factor 2 D (by decide) (by omega)
  let d := 3*a
  have hf : u+1=2^r*d := by rw [hD,ha]; dsimp [d]; ac_rfl
  have odd : d%2=1 := by dsimp [d]; omega
  let q := 3^r*d
  have hq : q%2=1 := by dsimp [q]; rw [Nat.mul_mod,Nat.pow_mod,odd]; simp
  have ht : q%3=0 := by dsimp [q,d]; simp [Nat.mul_left_comm,Nat.mul_mod]
  obtain ⟨hx,hy,_,_⟩ := cutPrefix u r d hf odd
  have e : 3^(r+1)*d = 3*q := by dsimp [q]; rw [Nat.pow_succ]; ac_rfl
  rw [e] at hx hy
  intro start
  have c := (along stable r _).mp start
  rw [hx] at c
  have cc := (along stable 2 _).mp c
  apply (along stable r _).mpr
  rw [hy]
  apply (along stable 2 _).mpr
  rcases TernaryBridge.cuts q hq ht with ⟨_,hm⟩ | ⟨_,w,_,nz,hl,hr⟩
  · rwa [← hm]
  · rw [hr]; exact base w (by omega) (hl ▸ cc)

-- D = 2+9h, A = (64D-6)/1.  X: EOEEOO; Y: EEOOEE.
theorem row9_2 (h : Nat) : run 6 (X (40+192*h)) = 9*(5+27*h)+8 ∧ run 6 (Y (40+192*h)) = Y (5+27*h) ∧ trace 6 (X (40+192*h)) = [0,1,0,0,1,1] ∧ trace 6 (Y (40+192*h)) = [0,0,1,1,0,0] := by
  have X0 : run 0 (X (40+192*h)) = 122+576*h := by unfold run X; omega
  have Xp0 : run 0 (X (40+192*h)) % 2 = 0 := by rw [X0]; omega
  have X1 : run 1 (X (40+192*h)) = 61+288*h := by rw [run, X0]; unfold F; split <;> omega
  have Xp1 : run 1 (X (40+192*h)) % 2 = 1 := by rw [X1]; omega
  have X2 : run 2 (X (40+192*h)) = 92+432*h := by rw [run, X1]; unfold F; split <;> omega
  have Xp2 : run 2 (X (40+192*h)) % 2 = 0 := by rw [X2]; omega
  have X3 : run 3 (X (40+192*h)) = 46+216*h := by rw [run, X2]; unfold F; split <;> omega
  have Xp3 : run 3 (X (40+192*h)) % 2 = 0 := by rw [X3]; omega
  have X4 : run 4 (X (40+192*h)) = 23+108*h := by rw [run, X3]; unfold F; split <;> omega
  have Xp4 : run 4 (X (40+192*h)) % 2 = 1 := by rw [X4]; omega
  have X5 : run 5 (X (40+192*h)) = 35+162*h := by rw [run, X4]; unfold F; split <;> omega
  have Xp5 : run 5 (X (40+192*h)) % 2 = 1 := by rw [X5]; omega
  have X6 : run 6 (X (40+192*h)) = 53+243*h := by rw [run, X5]; unfold F; split <;> omega
  have Y0 : run 0 (Y (40+192*h)) = 1100+5184*h := by unfold run Y; omega
  have Yp0 : run 0 (Y (40+192*h)) % 2 = 0 := by rw [Y0]; omega
  have Y1 : run 1 (Y (40+192*h)) = 550+2592*h := by rw [run, Y0]; unfold F; split <;> omega
  have Yp1 : run 1 (Y (40+192*h)) % 2 = 0 := by rw [Y1]; omega
  have Y2 : run 2 (Y (40+192*h)) = 275+1296*h := by rw [run, Y1]; unfold F; split <;> omega
  have Yp2 : run 2 (Y (40+192*h)) % 2 = 1 := by rw [Y2]; omega
  have Y3 : run 3 (Y (40+192*h)) = 413+1944*h := by rw [run, Y2]; unfold F; split <;> omega
  have Yp3 : run 3 (Y (40+192*h)) % 2 = 1 := by rw [Y3]; omega
  have Y4 : run 4 (Y (40+192*h)) = 620+2916*h := by rw [run, Y3]; unfold F; split <;> omega
  have Yp4 : run 4 (Y (40+192*h)) % 2 = 0 := by rw [Y4]; omega
  have Y5 : run 5 (Y (40+192*h)) = 310+1458*h := by rw [run, Y4]; unfold F; split <;> omega
  have Yp5 : run 5 (Y (40+192*h)) % 2 = 0 := by rw [Y5]; omega
  have Y6 : run 6 (Y (40+192*h)) = 155+729*h := by rw [run, Y5]; unfold F; split <;> omega
  exact ⟨by rw [X6]; omega, by rw [Y6]; unfold Y; omega, by simp only [trace, Xp0, Xp1, Xp2, Xp3, Xp4, Xp5] <;> rfl, by simp only [trace, Yp0, Yp1, Yp2, Yp3, Yp4, Yp5] <;> rfl⟩

-- D = 8+9h, A = (64D-6)/1.  X: EOEEOO; Y: EEOOEE.
theorem row9_8 (h : Nat) : run 6 (X (168+192*h)) = 9*(23+27*h)+8 ∧ run 6 (Y (168+192*h)) = Y (23+27*h) ∧ trace 6 (X (168+192*h)) = [0,1,0,0,1,1] ∧ trace 6 (Y (168+192*h)) = [0,0,1,1,0,0] := by
  have X0 : run 0 (X (168+192*h)) = 506+576*h := by unfold run X; omega
  have Xp0 : run 0 (X (168+192*h)) % 2 = 0 := by rw [X0]; omega
  have X1 : run 1 (X (168+192*h)) = 253+288*h := by rw [run, X0]; unfold F; split <;> omega
  have Xp1 : run 1 (X (168+192*h)) % 2 = 1 := by rw [X1]; omega
  have X2 : run 2 (X (168+192*h)) = 380+432*h := by rw [run, X1]; unfold F; split <;> omega
  have Xp2 : run 2 (X (168+192*h)) % 2 = 0 := by rw [X2]; omega
  have X3 : run 3 (X (168+192*h)) = 190+216*h := by rw [run, X2]; unfold F; split <;> omega
  have Xp3 : run 3 (X (168+192*h)) % 2 = 0 := by rw [X3]; omega
  have X4 : run 4 (X (168+192*h)) = 95+108*h := by rw [run, X3]; unfold F; split <;> omega
  have Xp4 : run 4 (X (168+192*h)) % 2 = 1 := by rw [X4]; omega
  have X5 : run 5 (X (168+192*h)) = 143+162*h := by rw [run, X4]; unfold F; split <;> omega
  have Xp5 : run 5 (X (168+192*h)) % 2 = 1 := by rw [X5]; omega
  have X6 : run 6 (X (168+192*h)) = 215+243*h := by rw [run, X5]; unfold F; split <;> omega
  have Y0 : run 0 (Y (168+192*h)) = 4556+5184*h := by unfold run Y; omega
  have Yp0 : run 0 (Y (168+192*h)) % 2 = 0 := by rw [Y0]; omega
  have Y1 : run 1 (Y (168+192*h)) = 2278+2592*h := by rw [run, Y0]; unfold F; split <;> omega
  have Yp1 : run 1 (Y (168+192*h)) % 2 = 0 := by rw [Y1]; omega
  have Y2 : run 2 (Y (168+192*h)) = 1139+1296*h := by rw [run, Y1]; unfold F; split <;> omega
  have Yp2 : run 2 (Y (168+192*h)) % 2 = 1 := by rw [Y2]; omega
  have Y3 : run 3 (Y (168+192*h)) = 1709+1944*h := by rw [run, Y2]; unfold F; split <;> omega
  have Yp3 : run 3 (Y (168+192*h)) % 2 = 1 := by rw [Y3]; omega
  have Y4 : run 4 (Y (168+192*h)) = 2564+2916*h := by rw [run, Y3]; unfold F; split <;> omega
  have Yp4 : run 4 (Y (168+192*h)) % 2 = 0 := by rw [Y4]; omega
  have Y5 : run 5 (Y (168+192*h)) = 1282+1458*h := by rw [run, Y4]; unfold F; split <;> omega
  have Yp5 : run 5 (Y (168+192*h)) % 2 = 0 := by rw [Y5]; omega
  have Y6 : run 6 (Y (168+192*h)) = 641+729*h := by rw [run, Y5]; unfold F; split <;> omega
  exact ⟨by rw [X6]; omega, by rw [Y6]; unfold Y; omega, by simp only [trace, Xp0, Xp1, Xp2, Xp3, Xp4, Xp5] <;> rfl, by simp only [trace, Yp0, Yp1, Yp2, Yp3, Yp4, Yp5] <;> rfl⟩

-- D = 5+9h, A = (256D-24)/1.  X: EEEOEEOO; Y: EOEEEEEO.
theorem row9_5 (h : Nat) : run 8 (X (418+768*h)) = 9*(14+27*h)+8 ∧ run 8 (Y (418+768*h)) = Y (14+27*h) ∧ trace 8 (X (418+768*h)) = [0,0,0,1,0,0,1,1] ∧ trace 8 (Y (418+768*h)) = [0,1,0,0,0,0,0,1] := by
  have X0 : run 0 (X (418+768*h)) = 1256+2304*h := by unfold run X; omega
  have Xp0 : run 0 (X (418+768*h)) % 2 = 0 := by rw [X0]; omega
  have X1 : run 1 (X (418+768*h)) = 628+1152*h := by rw [run, X0]; unfold F; split <;> omega
  have Xp1 : run 1 (X (418+768*h)) % 2 = 0 := by rw [X1]; omega
  have X2 : run 2 (X (418+768*h)) = 314+576*h := by rw [run, X1]; unfold F; split <;> omega
  have Xp2 : run 2 (X (418+768*h)) % 2 = 0 := by rw [X2]; omega
  have X3 : run 3 (X (418+768*h)) = 157+288*h := by rw [run, X2]; unfold F; split <;> omega
  have Xp3 : run 3 (X (418+768*h)) % 2 = 1 := by rw [X3]; omega
  have X4 : run 4 (X (418+768*h)) = 236+432*h := by rw [run, X3]; unfold F; split <;> omega
  have Xp4 : run 4 (X (418+768*h)) % 2 = 0 := by rw [X4]; omega
  have X5 : run 5 (X (418+768*h)) = 118+216*h := by rw [run, X4]; unfold F; split <;> omega
  have Xp5 : run 5 (X (418+768*h)) % 2 = 0 := by rw [X5]; omega
  have X6 : run 6 (X (418+768*h)) = 59+108*h := by rw [run, X5]; unfold F; split <;> omega
  have Xp6 : run 6 (X (418+768*h)) % 2 = 1 := by rw [X6]; omega
  have X7 : run 7 (X (418+768*h)) = 89+162*h := by rw [run, X6]; unfold F; split <;> omega
  have Xp7 : run 7 (X (418+768*h)) % 2 = 1 := by rw [X7]; omega
  have X8 : run 8 (X (418+768*h)) = 134+243*h := by rw [run, X7]; unfold F; split <;> omega
  have Y0 : run 0 (Y (418+768*h)) = 11306+20736*h := by unfold run Y; omega
  have Yp0 : run 0 (Y (418+768*h)) % 2 = 0 := by rw [Y0]; omega
  have Y1 : run 1 (Y (418+768*h)) = 5653+10368*h := by rw [run, Y0]; unfold F; split <;> omega
  have Yp1 : run 1 (Y (418+768*h)) % 2 = 1 := by rw [Y1]; omega
  have Y2 : run 2 (Y (418+768*h)) = 8480+15552*h := by rw [run, Y1]; unfold F; split <;> omega
  have Yp2 : run 2 (Y (418+768*h)) % 2 = 0 := by rw [Y2]; omega
  have Y3 : run 3 (Y (418+768*h)) = 4240+7776*h := by rw [run, Y2]; unfold F; split <;> omega
  have Yp3 : run 3 (Y (418+768*h)) % 2 = 0 := by rw [Y3]; omega
  have Y4 : run 4 (Y (418+768*h)) = 2120+3888*h := by rw [run, Y3]; unfold F; split <;> omega
  have Yp4 : run 4 (Y (418+768*h)) % 2 = 0 := by rw [Y4]; omega
  have Y5 : run 5 (Y (418+768*h)) = 1060+1944*h := by rw [run, Y4]; unfold F; split <;> omega
  have Yp5 : run 5 (Y (418+768*h)) % 2 = 0 := by rw [Y5]; omega
  have Y6 : run 6 (Y (418+768*h)) = 530+972*h := by rw [run, Y5]; unfold F; split <;> omega
  have Yp6 : run 6 (Y (418+768*h)) % 2 = 0 := by rw [Y6]; omega
  have Y7 : run 7 (Y (418+768*h)) = 265+486*h := by rw [run, Y6]; unfold F; split <;> omega
  have Yp7 : run 7 (Y (418+768*h)) % 2 = 1 := by rw [Y7]; omega
  have Y8 : run 8 (Y (418+768*h)) = 398+729*h := by rw [run, Y7]; unfold F; split <;> omega
  exact ⟨by rw [X8]; omega, by rw [Y8]; unfold Y; omega, by simp only [trace, Xp0, Xp1, Xp2, Xp3, Xp4, Xp5, Xp6, Xp7] <;> rfl, by simp only [trace, Yp0, Yp1, Yp2, Yp3, Yp4, Yp5, Yp6, Yp7] <;> rfl⟩

-- D = 4+27h, A = (64D-7)/3.  X: OOEEOO; Y: OEEOEO.
theorem row27_4 (h : Nat) : run 6 (X (27+192*h)) = 9*(11+81*h)+8 ∧ run 6 (Y (27+192*h)) = Y (11+81*h) ∧ trace 6 (X (27+192*h)) = [1,1,0,0,1,1] ∧ trace 6 (Y (27+192*h)) = [1,0,0,1,0,1] := by
  have X0 : run 0 (X (27+192*h)) = 83+576*h := by unfold run X; omega
  have Xp0 : run 0 (X (27+192*h)) % 2 = 1 := by rw [X0]; omega
  have X1 : run 1 (X (27+192*h)) = 125+864*h := by rw [run, X0]; unfold F; split <;> omega
  have Xp1 : run 1 (X (27+192*h)) % 2 = 1 := by rw [X1]; omega
  have X2 : run 2 (X (27+192*h)) = 188+1296*h := by rw [run, X1]; unfold F; split <;> omega
  have Xp2 : run 2 (X (27+192*h)) % 2 = 0 := by rw [X2]; omega
  have X3 : run 3 (X (27+192*h)) = 94+648*h := by rw [run, X2]; unfold F; split <;> omega
  have Xp3 : run 3 (X (27+192*h)) % 2 = 0 := by rw [X3]; omega
  have X4 : run 4 (X (27+192*h)) = 47+324*h := by rw [run, X3]; unfold F; split <;> omega
  have Xp4 : run 4 (X (27+192*h)) % 2 = 1 := by rw [X4]; omega
  have X5 : run 5 (X (27+192*h)) = 71+486*h := by rw [run, X4]; unfold F; split <;> omega
  have Xp5 : run 5 (X (27+192*h)) % 2 = 1 := by rw [X5]; omega
  have X6 : run 6 (X (27+192*h)) = 107+729*h := by rw [run, X5]; unfold F; split <;> omega
  have Y0 : run 0 (Y (27+192*h)) = 749+5184*h := by unfold run Y; omega
  have Yp0 : run 0 (Y (27+192*h)) % 2 = 1 := by rw [Y0]; omega
  have Y1 : run 1 (Y (27+192*h)) = 1124+7776*h := by rw [run, Y0]; unfold F; split <;> omega
  have Yp1 : run 1 (Y (27+192*h)) % 2 = 0 := by rw [Y1]; omega
  have Y2 : run 2 (Y (27+192*h)) = 562+3888*h := by rw [run, Y1]; unfold F; split <;> omega
  have Yp2 : run 2 (Y (27+192*h)) % 2 = 0 := by rw [Y2]; omega
  have Y3 : run 3 (Y (27+192*h)) = 281+1944*h := by rw [run, Y2]; unfold F; split <;> omega
  have Yp3 : run 3 (Y (27+192*h)) % 2 = 1 := by rw [Y3]; omega
  have Y4 : run 4 (Y (27+192*h)) = 422+2916*h := by rw [run, Y3]; unfold F; split <;> omega
  have Yp4 : run 4 (Y (27+192*h)) % 2 = 0 := by rw [Y4]; omega
  have Y5 : run 5 (Y (27+192*h)) = 211+1458*h := by rw [run, Y4]; unfold F; split <;> omega
  have Yp5 : run 5 (Y (27+192*h)) % 2 = 1 := by rw [Y5]; omega
  have Y6 : run 6 (Y (27+192*h)) = 317+2187*h := by rw [run, Y5]; unfold F; split <;> omega
  exact ⟨by rw [X6]; omega, by rw [Y6]; unfold Y; omega, by simp only [trace, Xp0, Xp1, Xp2, Xp3, Xp4, Xp5] <;> rfl, by simp only [trace, Yp0, Yp1, Yp2, Yp3, Yp4, Yp5] <;> rfl⟩

-- D = 13+27h, A = (64D-7)/3.  X: OOEEOO; Y: OEEOEO.
theorem row27_13 (h : Nat) : run 6 (X (91+192*h)) = 9*(38+81*h)+8 ∧ run 6 (Y (91+192*h)) = Y (38+81*h) ∧ trace 6 (X (91+192*h)) = [1,1,0,0,1,1] ∧ trace 6 (Y (91+192*h)) = [1,0,0,1,0,1] := by
  have X0 : run 0 (X (91+192*h)) = 275+576*h := by unfold run X; omega
  have Xp0 : run 0 (X (91+192*h)) % 2 = 1 := by rw [X0]; omega
  have X1 : run 1 (X (91+192*h)) = 413+864*h := by rw [run, X0]; unfold F; split <;> omega
  have Xp1 : run 1 (X (91+192*h)) % 2 = 1 := by rw [X1]; omega
  have X2 : run 2 (X (91+192*h)) = 620+1296*h := by rw [run, X1]; unfold F; split <;> omega
  have Xp2 : run 2 (X (91+192*h)) % 2 = 0 := by rw [X2]; omega
  have X3 : run 3 (X (91+192*h)) = 310+648*h := by rw [run, X2]; unfold F; split <;> omega
  have Xp3 : run 3 (X (91+192*h)) % 2 = 0 := by rw [X3]; omega
  have X4 : run 4 (X (91+192*h)) = 155+324*h := by rw [run, X3]; unfold F; split <;> omega
  have Xp4 : run 4 (X (91+192*h)) % 2 = 1 := by rw [X4]; omega
  have X5 : run 5 (X (91+192*h)) = 233+486*h := by rw [run, X4]; unfold F; split <;> omega
  have Xp5 : run 5 (X (91+192*h)) % 2 = 1 := by rw [X5]; omega
  have X6 : run 6 (X (91+192*h)) = 350+729*h := by rw [run, X5]; unfold F; split <;> omega
  have Y0 : run 0 (Y (91+192*h)) = 2477+5184*h := by unfold run Y; omega
  have Yp0 : run 0 (Y (91+192*h)) % 2 = 1 := by rw [Y0]; omega
  have Y1 : run 1 (Y (91+192*h)) = 3716+7776*h := by rw [run, Y0]; unfold F; split <;> omega
  have Yp1 : run 1 (Y (91+192*h)) % 2 = 0 := by rw [Y1]; omega
  have Y2 : run 2 (Y (91+192*h)) = 1858+3888*h := by rw [run, Y1]; unfold F; split <;> omega
  have Yp2 : run 2 (Y (91+192*h)) % 2 = 0 := by rw [Y2]; omega
  have Y3 : run 3 (Y (91+192*h)) = 929+1944*h := by rw [run, Y2]; unfold F; split <;> omega
  have Yp3 : run 3 (Y (91+192*h)) % 2 = 1 := by rw [Y3]; omega
  have Y4 : run 4 (Y (91+192*h)) = 1394+2916*h := by rw [run, Y3]; unfold F; split <;> omega
  have Yp4 : run 4 (Y (91+192*h)) % 2 = 0 := by rw [Y4]; omega
  have Y5 : run 5 (Y (91+192*h)) = 697+1458*h := by rw [run, Y4]; unfold F; split <;> omega
  have Yp5 : run 5 (Y (91+192*h)) % 2 = 1 := by rw [Y5]; omega
  have Y6 : run 6 (Y (91+192*h)) = 1046+2187*h := by rw [run, Y5]; unfold F; split <;> omega
  exact ⟨by rw [X6]; omega, by rw [Y6]; unfold Y; omega, by simp only [trace, Xp0, Xp1, Xp2, Xp3, Xp4, Xp5] <;> rfl, by simp only [trace, Yp0, Yp1, Yp2, Yp3, Yp4, Yp5] <;> rfl⟩

-- D = 1+27h, A = (128D-14)/3.  X: EOOEEOO; Y: EEEOOEO.
theorem row27_1 (h : Nat) : run 7 (X (12+384*h)) = 9*(2+81*h)+8 ∧ run 7 (Y (12+384*h)) = Y (2+81*h) ∧ trace 7 (X (12+384*h)) = [0,1,1,0,0,1,1] ∧ trace 7 (Y (12+384*h)) = [0,0,0,1,1,0,1] := by
  have X0 : run 0 (X (12+384*h)) = 38+1152*h := by unfold run X; omega
  have Xp0 : run 0 (X (12+384*h)) % 2 = 0 := by rw [X0]; omega
  have X1 : run 1 (X (12+384*h)) = 19+576*h := by rw [run, X0]; unfold F; split <;> omega
  have Xp1 : run 1 (X (12+384*h)) % 2 = 1 := by rw [X1]; omega
  have X2 : run 2 (X (12+384*h)) = 29+864*h := by rw [run, X1]; unfold F; split <;> omega
  have Xp2 : run 2 (X (12+384*h)) % 2 = 1 := by rw [X2]; omega
  have X3 : run 3 (X (12+384*h)) = 44+1296*h := by rw [run, X2]; unfold F; split <;> omega
  have Xp3 : run 3 (X (12+384*h)) % 2 = 0 := by rw [X3]; omega
  have X4 : run 4 (X (12+384*h)) = 22+648*h := by rw [run, X3]; unfold F; split <;> omega
  have Xp4 : run 4 (X (12+384*h)) % 2 = 0 := by rw [X4]; omega
  have X5 : run 5 (X (12+384*h)) = 11+324*h := by rw [run, X4]; unfold F; split <;> omega
  have Xp5 : run 5 (X (12+384*h)) % 2 = 1 := by rw [X5]; omega
  have X6 : run 6 (X (12+384*h)) = 17+486*h := by rw [run, X5]; unfold F; split <;> omega
  have Xp6 : run 6 (X (12+384*h)) % 2 = 1 := by rw [X6]; omega
  have X7 : run 7 (X (12+384*h)) = 26+729*h := by rw [run, X6]; unfold F; split <;> omega
  have Y0 : run 0 (Y (12+384*h)) = 344+10368*h := by unfold run Y; omega
  have Yp0 : run 0 (Y (12+384*h)) % 2 = 0 := by rw [Y0]; omega
  have Y1 : run 1 (Y (12+384*h)) = 172+5184*h := by rw [run, Y0]; unfold F; split <;> omega
  have Yp1 : run 1 (Y (12+384*h)) % 2 = 0 := by rw [Y1]; omega
  have Y2 : run 2 (Y (12+384*h)) = 86+2592*h := by rw [run, Y1]; unfold F; split <;> omega
  have Yp2 : run 2 (Y (12+384*h)) % 2 = 0 := by rw [Y2]; omega
  have Y3 : run 3 (Y (12+384*h)) = 43+1296*h := by rw [run, Y2]; unfold F; split <;> omega
  have Yp3 : run 3 (Y (12+384*h)) % 2 = 1 := by rw [Y3]; omega
  have Y4 : run 4 (Y (12+384*h)) = 65+1944*h := by rw [run, Y3]; unfold F; split <;> omega
  have Yp4 : run 4 (Y (12+384*h)) % 2 = 1 := by rw [Y4]; omega
  have Y5 : run 5 (Y (12+384*h)) = 98+2916*h := by rw [run, Y4]; unfold F; split <;> omega
  have Yp5 : run 5 (Y (12+384*h)) % 2 = 0 := by rw [Y5]; omega
  have Y6 : run 6 (Y (12+384*h)) = 49+1458*h := by rw [run, Y5]; unfold F; split <;> omega
  have Yp6 : run 6 (Y (12+384*h)) % 2 = 1 := by rw [Y6]; omega
  have Y7 : run 7 (Y (12+384*h)) = 74+2187*h := by rw [run, Y6]; unfold F; split <;> omega
  exact ⟨by rw [X7]; omega, by rw [Y7]; unfold Y; omega, by simp only [trace, Xp0, Xp1, Xp2, Xp3, Xp4, Xp5, Xp6] <;> rfl, by simp only [trace, Yp0, Yp1, Yp2, Yp3, Yp4, Yp5, Yp6] <;> rfl⟩

-- D = 19+27h, A = (128D-14)/3.  X: EOOEEOO; Y: EEEOOEO.
theorem row27_19 (h : Nat) : run 7 (X (268+384*h)) = 9*(56+81*h)+8 ∧ run 7 (Y (268+384*h)) = Y (56+81*h) ∧ trace 7 (X (268+384*h)) = [0,1,1,0,0,1,1] ∧ trace 7 (Y (268+384*h)) = [0,0,0,1,1,0,1] := by
  have X0 : run 0 (X (268+384*h)) = 806+1152*h := by unfold run X; omega
  have Xp0 : run 0 (X (268+384*h)) % 2 = 0 := by rw [X0]; omega
  have X1 : run 1 (X (268+384*h)) = 403+576*h := by rw [run, X0]; unfold F; split <;> omega
  have Xp1 : run 1 (X (268+384*h)) % 2 = 1 := by rw [X1]; omega
  have X2 : run 2 (X (268+384*h)) = 605+864*h := by rw [run, X1]; unfold F; split <;> omega
  have Xp2 : run 2 (X (268+384*h)) % 2 = 1 := by rw [X2]; omega
  have X3 : run 3 (X (268+384*h)) = 908+1296*h := by rw [run, X2]; unfold F; split <;> omega
  have Xp3 : run 3 (X (268+384*h)) % 2 = 0 := by rw [X3]; omega
  have X4 : run 4 (X (268+384*h)) = 454+648*h := by rw [run, X3]; unfold F; split <;> omega
  have Xp4 : run 4 (X (268+384*h)) % 2 = 0 := by rw [X4]; omega
  have X5 : run 5 (X (268+384*h)) = 227+324*h := by rw [run, X4]; unfold F; split <;> omega
  have Xp5 : run 5 (X (268+384*h)) % 2 = 1 := by rw [X5]; omega
  have X6 : run 6 (X (268+384*h)) = 341+486*h := by rw [run, X5]; unfold F; split <;> omega
  have Xp6 : run 6 (X (268+384*h)) % 2 = 1 := by rw [X6]; omega
  have X7 : run 7 (X (268+384*h)) = 512+729*h := by rw [run, X6]; unfold F; split <;> omega
  have Y0 : run 0 (Y (268+384*h)) = 7256+10368*h := by unfold run Y; omega
  have Yp0 : run 0 (Y (268+384*h)) % 2 = 0 := by rw [Y0]; omega
  have Y1 : run 1 (Y (268+384*h)) = 3628+5184*h := by rw [run, Y0]; unfold F; split <;> omega
  have Yp1 : run 1 (Y (268+384*h)) % 2 = 0 := by rw [Y1]; omega
  have Y2 : run 2 (Y (268+384*h)) = 1814+2592*h := by rw [run, Y1]; unfold F; split <;> omega
  have Yp2 : run 2 (Y (268+384*h)) % 2 = 0 := by rw [Y2]; omega
  have Y3 : run 3 (Y (268+384*h)) = 907+1296*h := by rw [run, Y2]; unfold F; split <;> omega
  have Yp3 : run 3 (Y (268+384*h)) % 2 = 1 := by rw [Y3]; omega
  have Y4 : run 4 (Y (268+384*h)) = 1361+1944*h := by rw [run, Y3]; unfold F; split <;> omega
  have Yp4 : run 4 (Y (268+384*h)) % 2 = 1 := by rw [Y4]; omega
  have Y5 : run 5 (Y (268+384*h)) = 2042+2916*h := by rw [run, Y4]; unfold F; split <;> omega
  have Yp5 : run 5 (Y (268+384*h)) % 2 = 0 := by rw [Y5]; omega
  have Y6 : run 6 (Y (268+384*h)) = 1021+1458*h := by rw [run, Y5]; unfold F; split <;> omega
  have Yp6 : run 6 (Y (268+384*h)) % 2 = 1 := by rw [Y6]; omega
  have Y7 : run 7 (Y (268+384*h)) = 1532+2187*h := by rw [run, Y6]; unfold F; split <;> omega
  exact ⟨by rw [X7]; omega, by rw [Y7]; unfold Y; omega, by simp only [trace, Xp0, Xp1, Xp2, Xp3, Xp4, Xp5, Xp6] <;> rfl, by simp only [trace, Yp0, Yp1, Yp2, Yp3, Yp4, Yp5, Yp6] <;> rfl⟩

-- D = 7+27h, A = (2048D-200)/3.  X: EEEOEEOEEOO; Y: EOEEEEEEOEO.
theorem row27_7 (h : Nat) : run 11 (X (1570+6144*h)) = 9*(20+81*h)+8 ∧ run 11 (Y (1570+6144*h)) = Y (20+81*h) ∧ trace 11 (X (1570+6144*h)) = [0,0,0,1,0,0,1,0,0,1,1] ∧ trace 11 (Y (1570+6144*h)) = [0,1,0,0,0,0,0,0,1,0,1] := by
  have X0 : run 0 (X (1570+6144*h)) = 4712+18432*h := by unfold run X; omega
  have Xp0 : run 0 (X (1570+6144*h)) % 2 = 0 := by rw [X0]; omega
  have X1 : run 1 (X (1570+6144*h)) = 2356+9216*h := by rw [run, X0]; unfold F; split <;> omega
  have Xp1 : run 1 (X (1570+6144*h)) % 2 = 0 := by rw [X1]; omega
  have X2 : run 2 (X (1570+6144*h)) = 1178+4608*h := by rw [run, X1]; unfold F; split <;> omega
  have Xp2 : run 2 (X (1570+6144*h)) % 2 = 0 := by rw [X2]; omega
  have X3 : run 3 (X (1570+6144*h)) = 589+2304*h := by rw [run, X2]; unfold F; split <;> omega
  have Xp3 : run 3 (X (1570+6144*h)) % 2 = 1 := by rw [X3]; omega
  have X4 : run 4 (X (1570+6144*h)) = 884+3456*h := by rw [run, X3]; unfold F; split <;> omega
  have Xp4 : run 4 (X (1570+6144*h)) % 2 = 0 := by rw [X4]; omega
  have X5 : run 5 (X (1570+6144*h)) = 442+1728*h := by rw [run, X4]; unfold F; split <;> omega
  have Xp5 : run 5 (X (1570+6144*h)) % 2 = 0 := by rw [X5]; omega
  have X6 : run 6 (X (1570+6144*h)) = 221+864*h := by rw [run, X5]; unfold F; split <;> omega
  have Xp6 : run 6 (X (1570+6144*h)) % 2 = 1 := by rw [X6]; omega
  have X7 : run 7 (X (1570+6144*h)) = 332+1296*h := by rw [run, X6]; unfold F; split <;> omega
  have Xp7 : run 7 (X (1570+6144*h)) % 2 = 0 := by rw [X7]; omega
  have X8 : run 8 (X (1570+6144*h)) = 166+648*h := by rw [run, X7]; unfold F; split <;> omega
  have Xp8 : run 8 (X (1570+6144*h)) % 2 = 0 := by rw [X8]; omega
  have X9 : run 9 (X (1570+6144*h)) = 83+324*h := by rw [run, X8]; unfold F; split <;> omega
  have Xp9 : run 9 (X (1570+6144*h)) % 2 = 1 := by rw [X9]; omega
  have X10 : run 10 (X (1570+6144*h)) = 125+486*h := by rw [run, X9]; unfold F; split <;> omega
  have Xp10 : run 10 (X (1570+6144*h)) % 2 = 1 := by rw [X10]; omega
  have X11 : run 11 (X (1570+6144*h)) = 188+729*h := by rw [run, X10]; unfold F; split <;> omega
  have Y0 : run 0 (Y (1570+6144*h)) = 42410+165888*h := by unfold run Y; omega
  have Yp0 : run 0 (Y (1570+6144*h)) % 2 = 0 := by rw [Y0]; omega
  have Y1 : run 1 (Y (1570+6144*h)) = 21205+82944*h := by rw [run, Y0]; unfold F; split <;> omega
  have Yp1 : run 1 (Y (1570+6144*h)) % 2 = 1 := by rw [Y1]; omega
  have Y2 : run 2 (Y (1570+6144*h)) = 31808+124416*h := by rw [run, Y1]; unfold F; split <;> omega
  have Yp2 : run 2 (Y (1570+6144*h)) % 2 = 0 := by rw [Y2]; omega
  have Y3 : run 3 (Y (1570+6144*h)) = 15904+62208*h := by rw [run, Y2]; unfold F; split <;> omega
  have Yp3 : run 3 (Y (1570+6144*h)) % 2 = 0 := by rw [Y3]; omega
  have Y4 : run 4 (Y (1570+6144*h)) = 7952+31104*h := by rw [run, Y3]; unfold F; split <;> omega
  have Yp4 : run 4 (Y (1570+6144*h)) % 2 = 0 := by rw [Y4]; omega
  have Y5 : run 5 (Y (1570+6144*h)) = 3976+15552*h := by rw [run, Y4]; unfold F; split <;> omega
  have Yp5 : run 5 (Y (1570+6144*h)) % 2 = 0 := by rw [Y5]; omega
  have Y6 : run 6 (Y (1570+6144*h)) = 1988+7776*h := by rw [run, Y5]; unfold F; split <;> omega
  have Yp6 : run 6 (Y (1570+6144*h)) % 2 = 0 := by rw [Y6]; omega
  have Y7 : run 7 (Y (1570+6144*h)) = 994+3888*h := by rw [run, Y6]; unfold F; split <;> omega
  have Yp7 : run 7 (Y (1570+6144*h)) % 2 = 0 := by rw [Y7]; omega
  have Y8 : run 8 (Y (1570+6144*h)) = 497+1944*h := by rw [run, Y7]; unfold F; split <;> omega
  have Yp8 : run 8 (Y (1570+6144*h)) % 2 = 1 := by rw [Y8]; omega
  have Y9 : run 9 (Y (1570+6144*h)) = 746+2916*h := by rw [run, Y8]; unfold F; split <;> omega
  have Yp9 : run 9 (Y (1570+6144*h)) % 2 = 0 := by rw [Y9]; omega
  have Y10 : run 10 (Y (1570+6144*h)) = 373+1458*h := by rw [run, Y9]; unfold F; split <;> omega
  have Yp10 : run 10 (Y (1570+6144*h)) % 2 = 1 := by rw [Y10]; omega
  have Y11 : run 11 (Y (1570+6144*h)) = 560+2187*h := by rw [run, Y10]; unfold F; split <;> omega
  exact ⟨by rw [X11]; omega, by rw [Y11]; unfold Y; omega, by simp only [trace, Xp0, Xp1, Xp2, Xp3, Xp4, Xp5, Xp6, Xp7, Xp8, Xp9, Xp10] <;> rfl, by simp only [trace, Yp0, Yp1, Yp2, Yp3, Yp4, Yp5, Yp6, Yp7, Yp8, Yp9, Yp10] <;> rfl⟩

-- D = 16+27h, A = (2048D-200)/3.  X: EEEOEEOEEOO; Y: EOEEEEEEOEO.
theorem row27_16 (h : Nat) : run 11 (X (3618+6144*h)) = 9*(47+81*h)+8 ∧ run 11 (Y (3618+6144*h)) = Y (47+81*h) ∧ trace 11 (X (3618+6144*h)) = [0,0,0,1,0,0,1,0,0,1,1] ∧ trace 11 (Y (3618+6144*h)) = [0,1,0,0,0,0,0,0,1,0,1] := by
  have X0 : run 0 (X (3618+6144*h)) = 10856+18432*h := by unfold run X; omega
  have Xp0 : run 0 (X (3618+6144*h)) % 2 = 0 := by rw [X0]; omega
  have X1 : run 1 (X (3618+6144*h)) = 5428+9216*h := by rw [run, X0]; unfold F; split <;> omega
  have Xp1 : run 1 (X (3618+6144*h)) % 2 = 0 := by rw [X1]; omega
  have X2 : run 2 (X (3618+6144*h)) = 2714+4608*h := by rw [run, X1]; unfold F; split <;> omega
  have Xp2 : run 2 (X (3618+6144*h)) % 2 = 0 := by rw [X2]; omega
  have X3 : run 3 (X (3618+6144*h)) = 1357+2304*h := by rw [run, X2]; unfold F; split <;> omega
  have Xp3 : run 3 (X (3618+6144*h)) % 2 = 1 := by rw [X3]; omega
  have X4 : run 4 (X (3618+6144*h)) = 2036+3456*h := by rw [run, X3]; unfold F; split <;> omega
  have Xp4 : run 4 (X (3618+6144*h)) % 2 = 0 := by rw [X4]; omega
  have X5 : run 5 (X (3618+6144*h)) = 1018+1728*h := by rw [run, X4]; unfold F; split <;> omega
  have Xp5 : run 5 (X (3618+6144*h)) % 2 = 0 := by rw [X5]; omega
  have X6 : run 6 (X (3618+6144*h)) = 509+864*h := by rw [run, X5]; unfold F; split <;> omega
  have Xp6 : run 6 (X (3618+6144*h)) % 2 = 1 := by rw [X6]; omega
  have X7 : run 7 (X (3618+6144*h)) = 764+1296*h := by rw [run, X6]; unfold F; split <;> omega
  have Xp7 : run 7 (X (3618+6144*h)) % 2 = 0 := by rw [X7]; omega
  have X8 : run 8 (X (3618+6144*h)) = 382+648*h := by rw [run, X7]; unfold F; split <;> omega
  have Xp8 : run 8 (X (3618+6144*h)) % 2 = 0 := by rw [X8]; omega
  have X9 : run 9 (X (3618+6144*h)) = 191+324*h := by rw [run, X8]; unfold F; split <;> omega
  have Xp9 : run 9 (X (3618+6144*h)) % 2 = 1 := by rw [X9]; omega
  have X10 : run 10 (X (3618+6144*h)) = 287+486*h := by rw [run, X9]; unfold F; split <;> omega
  have Xp10 : run 10 (X (3618+6144*h)) % 2 = 1 := by rw [X10]; omega
  have X11 : run 11 (X (3618+6144*h)) = 431+729*h := by rw [run, X10]; unfold F; split <;> omega
  have Y0 : run 0 (Y (3618+6144*h)) = 97706+165888*h := by unfold run Y; omega
  have Yp0 : run 0 (Y (3618+6144*h)) % 2 = 0 := by rw [Y0]; omega
  have Y1 : run 1 (Y (3618+6144*h)) = 48853+82944*h := by rw [run, Y0]; unfold F; split <;> omega
  have Yp1 : run 1 (Y (3618+6144*h)) % 2 = 1 := by rw [Y1]; omega
  have Y2 : run 2 (Y (3618+6144*h)) = 73280+124416*h := by rw [run, Y1]; unfold F; split <;> omega
  have Yp2 : run 2 (Y (3618+6144*h)) % 2 = 0 := by rw [Y2]; omega
  have Y3 : run 3 (Y (3618+6144*h)) = 36640+62208*h := by rw [run, Y2]; unfold F; split <;> omega
  have Yp3 : run 3 (Y (3618+6144*h)) % 2 = 0 := by rw [Y3]; omega
  have Y4 : run 4 (Y (3618+6144*h)) = 18320+31104*h := by rw [run, Y3]; unfold F; split <;> omega
  have Yp4 : run 4 (Y (3618+6144*h)) % 2 = 0 := by rw [Y4]; omega
  have Y5 : run 5 (Y (3618+6144*h)) = 9160+15552*h := by rw [run, Y4]; unfold F; split <;> omega
  have Yp5 : run 5 (Y (3618+6144*h)) % 2 = 0 := by rw [Y5]; omega
  have Y6 : run 6 (Y (3618+6144*h)) = 4580+7776*h := by rw [run, Y5]; unfold F; split <;> omega
  have Yp6 : run 6 (Y (3618+6144*h)) % 2 = 0 := by rw [Y6]; omega
  have Y7 : run 7 (Y (3618+6144*h)) = 2290+3888*h := by rw [run, Y6]; unfold F; split <;> omega
  have Yp7 : run 7 (Y (3618+6144*h)) % 2 = 0 := by rw [Y7]; omega
  have Y8 : run 8 (Y (3618+6144*h)) = 1145+1944*h := by rw [run, Y7]; unfold F; split <;> omega
  have Yp8 : run 8 (Y (3618+6144*h)) % 2 = 1 := by rw [Y8]; omega
  have Y9 : run 9 (Y (3618+6144*h)) = 1718+2916*h := by rw [run, Y8]; unfold F; split <;> omega
  have Yp9 : run 9 (Y (3618+6144*h)) % 2 = 0 := by rw [Y9]; omega
  have Y10 : run 10 (Y (3618+6144*h)) = 859+1458*h := by rw [run, Y9]; unfold F; split <;> omega
  have Yp10 : run 10 (Y (3618+6144*h)) % 2 = 1 := by rw [Y10]; omega
  have Y11 : run 11 (Y (3618+6144*h)) = 1289+2187*h := by rw [run, Y10]; unfold F; split <;> omega
  exact ⟨by rw [X11]; omega, by rw [Y11]; unfold Y; omega, by simp only [trace, Xp0, Xp1, Xp2, Xp3, Xp4, Xp5, Xp6, Xp7, Xp8, Xp9, Xp10] <;> rfl, by simp only [trace, Yp0, Yp1, Yp2, Yp3, Yp4, Yp5, Yp6, Yp7, Yp8, Yp9, Yp10] <;> rfl⟩

-- D = 3+3h, A = (8D-1)/1.  X: OOO; Y: OEO.
theorem row3_3 (h : Nat) : run 3 (X (7+8*h)) = 9*(8+9*h)+8 ∧ run 3 (Y (7+8*h)) = Y (8+9*h) ∧ trace 3 (X (7+8*h)) = [1,1,1] ∧ trace 3 (Y (7+8*h)) = [1,0,1] := by
  have X0 : run 0 (X (7+8*h)) = 23+24*h := by unfold run X; omega
  have Xp0 : run 0 (X (7+8*h)) % 2 = 1 := by rw [X0]; omega
  have X1 : run 1 (X (7+8*h)) = 35+36*h := by rw [run, X0]; unfold F; split <;> omega
  have Xp1 : run 1 (X (7+8*h)) % 2 = 1 := by rw [X1]; omega
  have X2 : run 2 (X (7+8*h)) = 53+54*h := by rw [run, X1]; unfold F; split <;> omega
  have Xp2 : run 2 (X (7+8*h)) % 2 = 1 := by rw [X2]; omega
  have X3 : run 3 (X (7+8*h)) = 80+81*h := by rw [run, X2]; unfold F; split <;> omega
  have Y0 : run 0 (Y (7+8*h)) = 209+216*h := by unfold run Y; omega
  have Yp0 : run 0 (Y (7+8*h)) % 2 = 1 := by rw [Y0]; omega
  have Y1 : run 1 (Y (7+8*h)) = 314+324*h := by rw [run, Y0]; unfold F; split <;> omega
  have Yp1 : run 1 (Y (7+8*h)) % 2 = 0 := by rw [Y1]; omega
  have Y2 : run 2 (Y (7+8*h)) = 157+162*h := by rw [run, Y1]; unfold F; split <;> omega
  have Yp2 : run 2 (Y (7+8*h)) % 2 = 1 := by rw [Y2]; omega
  have Y3 : run 3 (Y (7+8*h)) = 236+243*h := by rw [run, Y2]; unfold F; split <;> omega
  exact ⟨by rw [X3]; omega, by rw [Y3]; unfold Y; omega, by simp only [trace, Xp0, Xp1, Xp2] <;> rfl, by simp only [trace, Yp0, Yp1, Yp2] <;> rfl⟩

private theorem branch74 (stable : ∀ n, C n ↔ C (F n)) (base : ∀ w, ¬3 ∣ (w+1) → P C w)
    (u : Nat) (branch : u%81=74) : P C u := by
  have cc := cut stable base u (by omega)
  by_cases old : SevenBridges74.Covered u
  · rcases old with h | h | h | h | h | h | h | h | h
    · let k := u/81
      have eu : 74+81*k=u := by dsimp [k]; omega
      obtain ⟨rr,rg,_⟩ := TernaryFamilies.rank11 k
      rw [eu] at rg
      have nz := rr.mpr (rg.mpr (by omega))
      have hx := (TernaryFamilies.X11 k).1
      have hy := (TernaryFamilies.Y11 k).1
      rw [eu] at hx hy
      exact TernaryFamilies.transfer stable hx hy (base _ (by omega)) cc
    · let k := u/81
      have eu : 74+81*k=u := by dsimp [k]; omega
      obtain ⟨rr,rg,_⟩ := TernaryFamilies.rank11 k
      rw [eu] at rg
      have nz := rr.mpr (rg.mpr (by omega))
      have hx := (TernaryFamilies.X11 k).1
      have hy := (TernaryFamilies.Y11 k).1
      rw [eu] at hx hy
      exact TernaryFamilies.transfer stable hx hy (base _ (by omega)) cc
    · have e : 236+2187*(u/2187)=u := by omega
      have row := SevenBridges74.row236 (u/2187)
      rw [e] at row
      exact SevenBridges74.conditional row stable (base _ row.2.2.2.2) cc
    · have e : 479+2187*(u/2187)=u := by omega
      have row := SevenBridges74.row479 (u/2187)
      rw [e] at row
      exact SevenBridges74.conditional row stable (base _ row.2.2.2.2) cc
    · have e : 965+2187*(u/2187)=u := by omega
      have row := SevenBridges74.row965 (u/2187)
      rw [e] at row
      exact SevenBridges74.conditional row stable (base _ row.2.2.2.2) cc
    · have e : 1208+2187*(u/2187)=u := by omega
      have row := SevenBridges74.row1208 (u/2187)
      rw [e] at row
      exact SevenBridges74.conditional row stable (base _ row.2.2.2.2) cc
    · have e : 1451+2187*(u/2187)=u := by omega
      have row := SevenBridges74.row1451 (u/2187)
      rw [e] at row
      exact SevenBridges74.conditional row stable (base _ row.2.2.2.2) cc
    · have e : 1937+2187*(u/2187)=u := by omega
      have row := SevenBridges74.row1937 (u/2187)
      rw [e] at row
      exact SevenBridges74.conditional row stable (base _ row.2.2.2.2) cc
    · have e : 2180+2187*(u/2187)=u := by omega
      have row := SevenBridges74.row2180 (u/2187)
      rw [e] at row
      exact SevenBridges74.conditional row stable (base _ row.2.2.2.2) cc
  · rcases (SevenBridges74.coverage u branch).mp old with h | h
    · obtain ⟨v,nz,tr⟩ := EightBridges74.conditional722 u h stable
      exact tr (base v nz) cc
    · obtain ⟨v,nz,tr⟩ := EightBridges74.conditional1694 u h stable
      exact tr (base v nz) cc

theorem reserveOne (stable : ∀ n, C n ↔ C (F n)) (base : ∀ w, ¬3 ∣ (w+1) → P C w)
    (b65 : ∀ w, w%81=65 → P C w) (u D : Nat) (hu : u+1=3*D) (hd : ¬3 ∣ D) : P C u := by
  have cc := cut stable base u (by omega)
  have casesD : D%9=2 ∨ D%9=8 ∨ D%9=5 ∨ D%27=4 ∨ D%27=13 ∨ D%27=1 ∨ D%27=19 ∨ D%27=7 ∨ D%27=16 ∨ u%81=29 ∨ u%81=65 ∨ u%81=74 := by omega
  rcases casesD with h | h | h | h | h | h | h | h | h | h | h | h
  · have e : 5+27*(D/9)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row9_2 (D/9)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega)) cc
  · have e : 23+27*(D/9)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row9_8 (D/9)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega)) cc
  · have e : 14+27*(D/9)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row9_5 (D/9)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega)) cc
  · have e : 11+81*(D/27)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row27_4 (D/27)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega)) cc
  · have e : 38+81*(D/27)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row27_13 (D/27)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega)) cc
  · have e : 2+81*(D/27)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row27_1 (D/27)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega)) cc
  · have e : 56+81*(D/27)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row27_19 (D/27)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega)) cc
  · have e : 20+81*(D/27)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row27_7 (D/27)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega)) cc
  · have e : 47+81*(D/27)=u := by omega
    obtain ⟨hx,hy,_,_⟩ := row27_16 (D/27)
    rw [e] at hx hy
    exact TernaryFamilies.transfer stable hx hy (base _ (by omega)) cc
  · obtain ⟨v,nz,tr⟩ := ElevenBridges29.conditional u h stable
    exact tr (base v nz) cc
  · exact b65 u h
  · exact branch74 stable base u h

-- The same ternary unit t is carried to 8*t. This loses exactly two factors of 3.
theorem reserveDrop (e t u : Nat) (ht : ¬3 ∣ t) (hu : u+1=3^(e+2)*t) :
    ∃ v, v+1=3^e*(8*t) ∧ ¬3 ∣ (8*t) ∧ run 3 (X v)=9*u+8 ∧ run 3 (Y v)=Y u := by
  let k := 3^e*t
  have h : u+1=9*k := by rw [hu,Nat.pow_succ,Nat.pow_succ]; change _ = (3*3)*(3^e*t); ac_rfl
  have eq : 3^e*(8*t)=8*k := by dsimp [k]; ac_rfl
  have eu : 8+9*(k-1)=u := by omega
  obtain ⟨hx,hy,_,_⟩ := row3_3 (k-1)
  rw [eu] at hx hy
  exact ⟨_,by rw [eq]; omega,by omega,hx,hy⟩

theorem structural (stable : ∀ n, C n ↔ C (F n)) (base : ∀ w, ¬3 ∣ (w+1) → P C w)
    (b65 : ∀ w, w%81=65 → P C w) : ∀ u, P C u := by
  have byRank (e : Nat) : ∀ u t, u+1=3^e*t → ¬3 ∣ t → P C u := by
    induction e using Nat.strongRecOn with
    | ind e ih =>
      intro u t hu ht
      cases e with
      | zero => simp at hu; exact base u (by omega)
      | succ e =>
        cases e with
        | zero => exact reserveOne stable base b65 u t (by simpa using hu) ht
        | succ e =>
          obtain ⟨v,hv,hn,hx,hy⟩ := reserveDrop e t u ht hu
          have div : 3 ∣ (u+1) := by
            rw [hu,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm]
            exact ⟨_, rfl⟩
          exact TernaryFamilies.transfer stable hx hy (ih e (by omega) v (8*t) hv hn) (cut stable base u div)
  intro u
  obtain ⟨e,t,he,ht⟩ := factor 3 (u+1) (by decide) (by omega)
  exact byRank e u t he ht
end TernaryReduction
