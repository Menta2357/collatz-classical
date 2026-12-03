import A2CertifiedLanding
import A2SecondOne

namespace CollatzCharacterBridge.Front4bContractingBank

open StagedCylinder (Segment compose)
open TwosCompression (runStart runEnd)
open A2CertifiedLanding (Landing)

private theorem centered_bank {m r q : Nat} (enough : r≤m) :
    4^r*runEnd m q+3^r ≤ 3^r*runStart m q+4^r := by
  have split : m=r+(m-r) := by omega
  have p3 : 3^m=3^r*3^(m-r) := (congrArg (fun t : Nat => 3^t) split).trans (Nat.pow_add ..)
  have p4 : 4^m=4^r*4^(m-r) := (congrArg (fun t : Nat => 4^t) split).trans (Nat.pow_add ..)
  have order : 3^(m-r)≤4^(m-r) := Nat.pow_le_pow_left (by decide) _
  have scaled :
      4^r*(2*3^m*q) ≤ 3^r*(2*4^m*q) := by
    rw [p3,p4]
    calc
      _ = (4^r*2*3^r*q)*3^(m-r) := by ac_rfl
      _ ≤ (4^r*2*3^r*q)*4^(m-r) := Nat.mul_le_mul_left _ order
      _ = _ := by ac_rfl
  simp only [runStart,runEnd,Nat.mul_add,Nat.mul_one]
  calc
    _ = 4^r*(2*3^m*q)+(4^r+3^r) := by ac_rfl
    _ ≤ 3^r*(2*4^m*q)+(4^r+3^r) := Nat.add_le_add_right scaled _
    _ = _ := by ac_rfl

/-- The extra guard is either a long enough bank or a second rupture
valuation of at least two. The two last edges are the physical ones. -/
theorem affine_bound {m q Y U b : Nat} (nonempty : 1≤m)
    (one : Segment (runEnd m q) Y 1 1 1) (last : Segment Y U 1 b 1)
    (strong : 2≤b ∨ 3≤m) (positive : 1≤b) :
    256*U≤243*runStart m q+653 := by
  have first : 2*Y=3*runEnd m q+1 := one.book
  have final : 2^b*U=3*Y+1 := last.book
  rcases strong with hb|hm
  · have p : 4≤2^b := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hb
    have le := Nat.mul_le_mul_right U p
    have bank := centered_bank (q:=q) nonempty
    simp only [Nat.reducePow] at bank le
    rw [final] at le
    omega
  · have p : 2≤2^b := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) positive
    have le := Nat.mul_le_mul_right U p
    have bank := centered_bank (q:=q) hm
    simp only [Nat.reducePow] at bank le
    rw [final] at le
    omega

/-- Compose the actual bank, one and final rupture from the same N. -/
theorem contracting_history {N m q Y U b j S B : Nat}
    (history : Segment N (runStart m q) j S B) (nonempty : 1≤m)
    (one : Segment (runEnd m q) Y 1 1 1) (last : Segment Y U 1 b 1)
    (strong : 2≤b ∨ 3≤m) (positive : 1≤b) :
    let C := 9*(4^m-3^m)+5*4^m
    256*U≤243*runStart m q+653 ∧
      Segment N U (j+(m+2)) (S+(2*m+1+b)) (3^(m+2)*B+2^S*C) := by
  have twos := A2SecondOne.twos_segment m q
  have pair : Segment (runEnd m q) U 2 (1+b) 5 := compose one last
  have power : (2:Nat)^(2*m)=4^m := TwosCompression.power_conversion m
  have localBook :
      Segment (runStart m q) U (m+2) (2*m+1+b) (9*(4^m-3^m)+5*4^m) := by
    simpa only [power,Nat.reducePow,← Nat.add_assoc,Nat.mul_comm 5] using compose twos pair
  exact ⟨affine_bound nonempty one last strong positive,compose history localBook⟩

/-- Every recognized bank above the A2 window lowers the checkpoint. -/
theorem strict_above {N R U : Nat} (seed : 32≤N) (high : 2*N+1≤R)
    (bound : 256*U≤243*R+653) : U<R := by omega

/-- Closing a family of banks under physical continuation forces a
landing, preserving the original N and the full history. -/
theorem lands_when_banks_continue {N R j S B : Nat} (seed : 32≤N)
    (start : Segment N R j S B) (pos : 0<R) (odd : R%2=1)
    (admitted : Nat → Prop) (entry : admitted R)
    (continues : ∀ {x k s C : Nat}, admitted x → Segment N x k s C → 2*N+1≤x →
       ∃ m q Y U b : Nat, x=runStart m q ∧ 1≤m ∧ 1≤b ∧ (2≤b ∨ 3≤m) ∧
         Segment (runEnd m q) Y 1 1 1 ∧ Segment Y U 1 b 1 ∧
           (U<2*N+1 ∨ admitted U)) :
    ∃ U k s C : Nat, U≤R ∧ U<2*N+1 ∧
      Segment N U k s C ∧ Landing N U := by
  induction R using Nat.strongRecOn generalizing j S B with
  | ind R ih =>
    by_cases inside : R<2*N+1
    · exact ⟨R,j,S,B,Nat.le_refl _,inside,start,
        A2CertifiedLanding.reduce_window_certified (by omega) start pos odd inside⟩
    · have high : 2*N+1≤R := by omega
      obtain ⟨m,q,Y,U,b,shape,hm,hb,hs,h1,h2,readmission⟩ := continues entry start high
      have hist : Segment N (runStart m q) j S B := shape ▸ start
      obtain ⟨bound,book⟩ := contracting_history hist hm h1 h2 hs hb
      rw [←shape] at bound
      have lower := strict_above seed high bound
      have endpoint := A2Header.physical_endpoint h2.physical
      have up : 0<U := endpoint ▸ step_pos Y
      have uo : U%2=1 := endpoint ▸ step_odd Y
      rcases readmission with window|returns
      · exact ⟨U,_,_,_,Nat.le_of_lt lower,window,book,
          A2CertifiedLanding.reduce_window_certified (by omega) book up uo window⟩
      · obtain ⟨z,k,s,C,less,limit,fromN,done⟩ := ih U lower book up uo returns
        exact ⟨z,k,s,C,Nat.le_trans less (Nat.le_of_lt lower),limit,fromN,done⟩

end CollatzCharacterBridge.Front4bContractingBank
