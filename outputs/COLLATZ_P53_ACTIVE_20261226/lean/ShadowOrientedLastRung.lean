import ShadowOrientedLexMinimum
namespace ShadowOrientedLastRung
open ShadowOrientedHeightLadder ShadowOrientedHeightVariableEdge ShadowOrientedHeightGrowth
open ShadowOrientedLexMinimum ShadowOrientedMinimum CollatzCharacterBridge.CoberturaInverted
open TerrasClock ShadowOrientedHeightPeriod
set_option maxHeartbeats 1500000

theorem invertLast {a b n c i : Nat} (hc : 0<c) (odd : c%2=1)
    (low : 3*X b+1=2^(n+14)*c) (high : 3*X a+1=2^(n+20)*c)
    (wi : (if (3^(n+15)*c)%4=1 then 3^(n+15)*c else 3*(3^(n+15)*c))=4*X i+1)
    (Ba : Bi a) (Bb : Bi b) (B0 : Bi i) (B1 : Bi (next i)) :
    Bi (next (next i)) := by
  have L := ShadowOriented17Reduce.reduction (a:=b) (n:=n+9) hc low
  have H := ShadowOriented17Reduce.reduction (a:=a) (n:=n+15) hc high
  let u := 3^(n+15)*c
  let W := if u%4=1 then u else 3*u
  have P : 3^(n+21)*c=729*u := by
    have E : 3^(n+21)=3^(n+15)*729 := Nat.pow_add 3 (n+15) 6
    unfold u
    rw [E,Nat.mul_comm (3^(n+15)) 729,Nat.mul_assoc]
  have Lx := converges_shift (X b) (n+9+5)
  have Ly := converges_shift (Y b) (n+9+5)
  rw [L.1] at Lx
  rw [L.2] at Ly
  change Converges (u-1) ↔ Converges (Y b) at Ly
  have Hx := converges_shift (X a) (n+15+5)
  have Hy := converges_shift (Y a) (n+15+5)
  rw [H.1] at Hx
  rw [H.2,show n+15+6=n+21 by omega,P] at Hy
  have E : Converges (u-1) ↔ Converges (729*u-1) :=
    Ly.trans (Bb.symm.trans (Lx.symm.trans (Hx.trans (Ba.trans Hy.symm))))
  have uodd : u%2=1 := by unfold u; simp [Nat.mul_mod,Nat.pow_mod,odd]
  have Wlink : Converges (W-1) ↔ Converges (729*W-1) := by
    by_cases h : u%4=1
    · simpa only [W,h,if_true] using E
    · have h3 : u%4=3 := by omega
      have A := samePair h3
      have B := samePair (u:=729*u) (by omega)
      have T := A.symm.trans (E.trans B)
      rw [show 3*(729*u)=729*(3*u) by omega] at T
      simpa only [W,h,if_false] using T
  have F : W=4*X i+1 := wi
  have F0 : W-1=4*X i := by omega
  have F1 : 729*W-1=4*Y (next (next i)) := by unfold X Y next at *; omega
  rw [F0,F1,peel4,peel4] at Wlink
  have b0 : Converges (X i) ↔ Converges (X (next i)) := by rw [nextX i]; exact B0
  have b1 : Converges (X (next i)) ↔ Converges (X (next (next i))) := by rw [nextX (next i)]; exact B1
  exact b1.symm.trans (b0.symm.trans Wlink)

/-- If a high edge selects the last rung, its child cannot be a
    lexicographic oriented minimum. The previous root and the two earlier
    rungs are priced below that child, including the equality tie in reverse. -/
theorem excludeLast {n m s c d : Nat} (hs : s=4∨s=5) (C : Core n c)
    (dodd : d%2=1) (H : Holds (edge n m s) c d) (r : Bool) :
    ¬LexMinimum (idx m d) r := by
  intro LM
  have hs6 : s<6 := by omega
  obtain ⟨D,Ea,Ed,i,Wi,J⟩ := realEdge hs6 C dodd H
  have J2 : idx m d=next (next i) := by
    rcases hs with e|e <;> subst s <;> exact J
  have G := growIndex C dodd H
  have hc : 0<c := by have := C.1; omega
  have CL : c%2=1 := C.1
  obtain ⟨b,bl,L⟩ := lowerExists (a:=idx n c) (n:=n+9) hc Ea
  have alt : idx n c<idx m d := by omega
  have blt : b<idx m d := by omega
  have ilt : i<idx m d := by rw [J2]; unfold next; omega
  have jlt : next i<idx m d := by rw [J2]; unfold next; omega
  have ap : Y (idx n c)≤value (idx m d) r := by
    cases r <;> simp only [value,Bool.false_eq_true,if_false,if_true,X,Y] <;> omega
  have bp : Y b≤value (idx m d) r := by
    cases r <;> simp only [value,Bool.false_eq_true,if_false,if_true,X,Y] <;> omega
  have ip : Y i≤value (idx m d) r := by
    rw [J2]; cases r <;> simp only [value,Bool.false_eq_true,if_false,if_true,X,Y,next] <;> omega
  have jp : Y (next i)≤value (idx m d) r := by
    rw [J2]; cases r <;> simp only [value,Bool.false_eq_true,if_false,if_true,X,Y,next] <;> omega
  have E := invertLast hc CL L Ea Wi (biLower LM alt ap) (biLower LM blt bp)
    (biLower LM ilt ip) (biLower LM jlt jp)
  rw [← J2] at E
  have Bad := LM.1.1
  cases r
  · exact Bad.2 (E.mp Bad.1)
  · exact Bad.2 (E.mpr Bad.1)
end ShadowOrientedLastRung
