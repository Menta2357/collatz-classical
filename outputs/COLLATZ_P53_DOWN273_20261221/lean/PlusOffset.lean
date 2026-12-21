import AnyOffset
namespace PlusOffset
open GapSelector (F run)

private theorem rw0 (w : Nat) : F (2*w+1)=3*w+2 := by
  unfold F
  have hn : (2*w+1)%2≠0 := by omega
  rw [if_neg hn]
  omega

private theorem left1 (D w : Nat) (dOdd : D%2=1) :
    F ((3*D)*(2*w+1)+1)=D*(3*w+2)-(D-1)/2 := by
  have l : (3*D)*(2*w+1)=6*(D*w)+3*D := by simp only [Nat.mul_add,Nat.mul_one]; ac_rfl
  have r : D*(3*w+2)=3*(D*w)+2*D := by simp only [Nat.mul_add]; ac_rfl
  rw [l,r]
  unfold F
  have eq : (3*D+6*(D*w)+1)%2=0 := by omega
  have E : (6*(D*w)+3*D+1)%2=0 := by omega
  rw [if_pos E]
  omega

private theorem left2 (D w : Nat) (dOdd : D%2=1) (dp : 9≤D) :
    F (D*(2*w+1)+2)=D*(3*w+2)-(D-7)/2 := by
  have l : D*(2*w+1)=2*(D*w)+D := by simp only [Nat.mul_add,Nat.mul_one]; ac_rfl
  have r : D*(3*w+2)=3*(D*w)+2*D := by simp only [Nat.mul_add]; ac_rfl
  rw [l,r]
  unfold F
  have E : (2*(D*w)+D+2)%2≠0 := by omega
  rw [if_neg E]
  omega

theorem plusOne (k b d : Nat) (hd : d%2=1) :
    ∃ t h, ∀ z, let s := 2*(b+d*(t+2^h*z))+1
      run (h+1) (3^(k+2)*s+1)=run (h+1) s := by
  let D := 3^(k+1)
  have odd : D%2=1 := RationalEntry.powOdd _
  have dp : 3≤D := by unfold D; rw [Nat.pow_succ]; have hp : 0<(3:Nat)^k := Nat.pow_pos (by decide); omega
  have dob : (3*d)%2=1 := by rw [Nat.mul_mod,hd]
  obtain ⟨t,h,H⟩ := AnyOffset.minusOffset (k+1) ((D-1)/2) (3*b+2) (3*d) (by omega) dob
  refine ⟨t,h,?_⟩
  intro z
  dsimp only
  have poweq : 3^(k+2)=3*D := by unfold D; rw [Nat.pow_succ]; ac_rfl
  rw [poweq,run,run,left1 _ _ odd,rw0]
  have e : 3*(b+d*(t+2^h*z))+2 = (3*b+2)+(3*d)*(t+2^h*z) := by
    simp only [Nat.mul_add]; ac_rfl
  rw [e]
  exact H z

theorem plusTwo (k b d : Nat) (hd : d%2=1) :
    ∃ t h, ∀ z, let s := 2*(b+d*(t+2^h*z))+1
      run (h+1) (3^(k+2)*s+2)=run (h+1) s := by
  let D := 3^(k+2)
  have odd : D%2=1 := RationalEntry.powOdd _
  have dp : 9≤D := by unfold D; rw [Nat.pow_succ,Nat.pow_succ]; have hp : 0<(3:Nat)^k := Nat.pow_pos (by decide); omega
  have dob : (3*d)%2=1 := by rw [Nat.mul_mod,hd]
  obtain ⟨t,h,H⟩ := AnyOffset.minusOffset (k+2) ((D-7)/2) (3*b+2) (3*d) (by omega) dob
  refine ⟨t,h,?_⟩
  intro z
  dsimp only
  rw [run,run,left2 _ _ odd dp,rw0]
  have e : 3*(b+d*(t+2^h*z))+2 = (3*b+2)+(3*d)*(t+2^h*z) := by
    simp only [Nat.mul_add]; ac_rfl
  rw [e]
  exact H z
#print axioms plusOne
#print axioms plusTwo
end PlusOffset
