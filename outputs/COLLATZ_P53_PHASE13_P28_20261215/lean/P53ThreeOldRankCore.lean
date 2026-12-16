import P53ThreeRestore

namespace P53Three

set_option maxHeartbeats 3000000

private theorem affineMargin (a da b db lo hi t : Nat)
    (h0 : 4096*hi*(2*b+1)<729*lo*(2*a+1))
    (h1 : 4096*hi*db≤729*lo*da) :
    4096*(hi*(2*(b+db*t)+1)) < 729*(lo*(2*(a+da*t)+1)) := by
  calc
    _ = 4096*hi*(2*b+1)+(4096*hi*db)*(2*t) := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      omega
    _ < 729*lo*(2*a+1)+(729*lo*da)*(2*t) :=
      Nat.add_lt_add_of_lt_of_le h0 (Nat.mul_le_mul_right (2*t) h1)
    _ = _ := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      omega

theorem oldBound (a da b db lo hi t : Nat)
    (low : lo≤weight (a+da*t))
    (high : weight (b+db*t)≤hi)
    (h0 : 4096*hi*(2*b+1)<729*lo*(2*a+1))
    (h1 : 4096*hi*db≤729*lo*da) :
    Down (a+da*t) (b+db*t) := by
  have hmid := affineMargin a da b db lo hi t h0 h1
  unfold Down rank
  calc
    4096*(weight (b+db*t)*(2*(b+db*t)+1)) ≤
      4096*(hi*(2*(b+db*t)+1)) :=
        Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right _ high)
    _ < 729*(lo*(2*(a+da*t)+1)) := hmid
    _ ≤ 729*(weight (a+da*t)*(2*(a+da*t)+1)) :=
      Nat.mul_le_mul_left 729 (Nat.mul_le_mul_right _ low)

theorem lowerOne (i : Nat) : 1≤weight i := by
  unfold weight
  split <;> (try split) <;> (try split) <;> omega

theorem lowerA (a da t : Nat) (ha : a%2048=683) (hd : da%2048=0) :
    1048576≤weight (a+da*t) := by
  have phase : (a+da*t)%2048=683 := by
    simp [Nat.add_mod,Nat.mul_mod,ha,hd]
  simp [weight,phase]

theorem lowerG (a da t : Nat) (ha : a%2048=1365) (hd : da%2048=0) :
    4096≤weight (a+da*t) := by
  have phase : (a+da*t)%2048=1365 := by
    simp [Nat.add_mod,Nat.mul_mod,ha,hd]
  have na : (a+da*t)%2048≠683 := by omega
  simp [weight,na,phase]

theorem upperOne (b db t : Nat)
    (na : b%Nat.gcd db 2048≠683%Nat.gcd db 2048)
    (ng : b%Nat.gcd db 2048≠1365%Nat.gcd db 2048)
    (nd : b%Nat.gcd db 1179648≠771%Nat.gcd db 1179648) :
    weight (b+db*t)≤1 := by
  have a := affineAvoid (t:=t) na
  have g := affineAvoid (t:=t) ng
  have d := affineAvoid (t:=t) nd
  simp [weight,a,g,d]

theorem upper20 (b db t : Nat)
    (na : b%Nat.gcd db 2048≠683%Nat.gcd db 2048)
    (ng : b%Nat.gcd db 2048≠1365%Nat.gcd db 2048) :
    weight (b+db*t)≤20 := by
  have a := affineAvoid (t:=t) na
  have g := affineAvoid (t:=t) ng
  simp [weight,a,g]
  split <;> omega

theorem upper4096 (b db t : Nat)
    (na : b%Nat.gcd db 2048≠683%Nat.gcd db 2048) :
    weight (b+db*t)≤4096 := by
  have a := affineAvoid (t:=t) na
  simp [weight,a]
  split <;> (try split) <;> omega

theorem upperMax (i : Nat) : weight i≤1048576 := by
  unfold weight
  split <;> (try split) <;> (try split) <;> omega

end P53Three
