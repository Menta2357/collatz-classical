import ShadowOrientedPositive3RowsTT
namespace ShadowOrientedPositiveCompleteV2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open ShadowOrientedExternalChecker ShadowOrientedPositiveTightChecker
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

theorem rowCover (phase rev : Bool) (i : Nat) (hi : i<32) :
    ∃ c : Row, ShadowOrientedPositiveTightChecker.valid phase rev c=true ∧ c.v.a=27*(2*i+1) ∧ c.v.d=1728 := by
  cases phase <;> cases rev
  · obtain ⟨c,hm,A,B⟩:=ShadowOrientedPositive3RowsFF.get i hi
    exact ⟨c,List.all_eq_true.mp ShadowOrientedPositive3RowsFF.ok c hm,A,B⟩
  · obtain ⟨c,hm,A,B⟩:=ShadowOrientedPositive3RowsFT.get i hi
    exact ⟨c,List.all_eq_true.mp ShadowOrientedPositive3RowsFT.ok c hm,A,B⟩
  · obtain ⟨c,hm,A,B⟩:=ShadowOrientedPositive3RowsTF.get i hi
    exact ⟨c,List.all_eq_true.mp ShadowOrientedPositive3RowsTF.ok c hm,A,B⟩
  · obtain ⟨c,hm,A,B⟩:=ShadowOrientedPositive3RowsTT.get i hi
    exact ⟨c,List.all_eq_true.mp ShadowOrientedPositive3RowsTT.ok c hm,A,B⟩

theorem cover {a : Nat} {phase rev : Bool} (d : Nat) (hd : d%2=1)
    (min : Minimal a rev)
    (bound : (if rev then if phase then 4*(27*d) else 5*(27*d) else 34*(27*d))≤value a rev)
    (HX : Converges (X a) ↔ Converges (if phase then 27*d+1 else 2*(27*d)+1))
    (HY : Converges (Y a) ↔ Converges (if phase then 2*(27*d)+1 else 3*(27*d)+1)) : False := by
  let i:=(d%64)/2
  let t:=d/64
  have I : i<32 := by unfold i; omega
  have D : d=2*i+1+64*t := by unfold i t; omega
  obtain ⟨c,ok,A,B⟩:=rowCover phase rev i I
  have V : c.v.at t=27*d := by unfold Prog.at; rw [A,B,D]; omega
  apply ShadowOrientedPositiveTightChecker.sound phase rev c ok t min
  · rw [tightBudgetAt,V]; exact bound
  · rw [xAt,V]; exact HX
  · rw [yAt,V]; exact HY

theorem powerLE (k : Nat) : 3^k≤4^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ,Nat.pow_succ]; omega

theorem powerOdd (k : Nat) : 3^k%2=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem even {a k c : Nat} (hc : c%2=1) (eq : a=2^(2*k+6)*c) (rev : Bool) :
    ¬Minimal a rev := by
  intro LM
  let d:=3^k*c
  have D : 3^(k+3)*c=27*d := by unfold d; rw [Nat.pow_add,show (3:Nat)^3=27 by decide]; ac_rfl
  have hd : d%2=1 := by unfold d; rw [Nat.mul_mod,powerOdd,hc]
  have A : a=64*(4^k*c) := by
    rw [eq,show 2*k+6=6+2*k by omega,Nat.pow_add,Nat.pow_mul,show (2:Nat)^6=64 by decide,show (2:Nat)^2=4 by decide,Nat.mul_assoc]
  have H := Nat.mul_le_mul_right c (powerLE k)
  change d≤4^k*c at H
  obtain ⟨L,R⟩:=ShadowOrientedPositiveNormalizeV2.even eq
  rw [D] at L R
  apply cover (phase:=false) d hd LM
  · cases rev <;> simp [value,X,Y,A] <;> omega
  · exact L
  · exact R

theorem odd {a k c : Nat} (hc : c%2=1) (eq : a=2^(2*k+7)*c) (rev : Bool) :
    ¬Minimal a rev := by
  intro LM
  let d:=3^(k+1)*c
  have D : 3^(k+4)*c=27*d := by
    unfold d
    have H : 3^(k+4)=3^(k+1)*27 := by
      calc
        _ = 3^(k+1+3) := congrArg (fun x : Nat => 3^x) (by omega)
        _ = _ := by rw [Nat.pow_add,show (3:Nat)^3=27 by decide]
    rw [H]; ac_rfl
  have hd : d%2=1 := by unfold d; rw [Nat.mul_mod,powerOdd,hc]
  have A : a=128*(4^k*c) := by
    rw [eq,show 2*k+7=7+2*k by omega,Nat.pow_add,Nat.pow_mul,show (2:Nat)^7=128 by decide,show (2:Nat)^2=4 by decide,Nat.mul_assoc]
  have H := Nat.mul_le_mul_right c (powerLE k)
  have E : d=3*(3^k*c) := by unfold d; rw [Nat.pow_succ]; ac_rfl
  obtain ⟨L,R⟩:=ShadowOrientedPositiveNormalizeV2.odd eq
  rw [D] at L R
  apply cover (phase:=true) d hd LM
  · cases rev <;> simp [value,X,Y,A] <;> rw [E] <;> omega
  · exact L
  · exact R

theorem dyadic (n : Nat) (hn : 0<n) : ∃ h c : Nat, 0<c ∧ c%2=1 ∧ n=2^h*c := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n%2=0
    · have R : n=2*(n/2) := by omega
      obtain ⟨k,c,hc,prim,E⟩:=ih (n/2) (by omega) (by omega)
      refine ⟨k+1,c,hc,prim,?_⟩
      calc
        n = 2*(n/2) := R
        _ = 2*(2^k*c) := congrArg (fun x : Nat => 2*x) E
        _ = _ := by rw [Nat.pow_succ]; ac_rfl
    · exact ⟨0,n,hn,by omega,by simp⟩

/-- Entire positive sector a≡0 mod64, no upper dyadic height and both
orientations. The same narrow score is full on this sector. -/
theorem exclude64 {a : Nat} (ha : 0<a) (mod64 : a%64=0) (rev : Bool) : ¬WMin a rev := by
  intro LM
  have full : ShadowOrientedPrice43NarrowDual.score a rev=4*value a rev := by
    cases rev
    · have N : a%8192≠8191 := by omega
      simp [ShadowOrientedPrice43NarrowDual.score,value,N]
    · have N : a%8192≠5460 := by omega
      simp [ShadowOrientedPrice43NarrowDual.score,value,N]
  have min := physical LM full
  obtain ⟨h,c,hc,prim,E⟩ := dyadic (a/64) (by omega)
  have A : a=2^(h+6)*c := by
    have H : a=64*(a/64) := by omega
    rw [H,E,Nat.pow_add,show (2:Nat)^6=64 by decide]; ac_rfl
  by_cases P : h%2=0
  · have H : h+6=2*(h/2)+6 := by omega
    rw [H] at A
    exact even prim A rev min
  · have H : h+6=2*(h/2)+7 := by omega
    rw [H] at A
    exact odd prim A rev min
end ShadowOrientedPositiveCompleteV2
