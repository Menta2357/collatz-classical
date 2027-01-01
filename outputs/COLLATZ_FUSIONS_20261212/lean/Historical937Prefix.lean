import Historical937Price

namespace Historical937Prefix

open Nexo701 TernaryBridge Historical937Price

def affineStep (a b : Nat) : Nat × Nat :=
  if a % 2 = 0 then (a/2, b/2) else ((3*a+1)/2, 3*(b/2))

def replay : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, ab => some ab
  | n+1, ab => (replay n ab).bind fun (a,b) =>
      if b % 2 = 0 then some (affineStep a b) else none

private theorem affineStep_sound (a b p : Nat) (he : b%2=0) :
    F (a+b*p) = (affineStep a b).1 + (affineStep a b).2*p := by
  let d := (b/2)*p
  have hb : b = 2*(b/2) := by omega
  have bp : b*p = 2*d := by
    calc
      b*p = (2*(b/2))*p := congrArg (·*p) hb
      _ = 2*d := by simp only [d, Nat.mul_assoc]
  have parity : (a+b*p)%2=a%2 := by rw [bp]; omega
  unfold F affineStep
  rw [parity]
  by_cases ha : a%2=0
  · rw [if_pos ha,if_pos ha,bp]
    change (a+2*d)/2=a/2+d
    omega
  · rw [if_neg ha,if_neg ha,bp]
    change (3*(a+2*d)+1)/2=(3*a+1)/2+(3*(b/2))*p
    rw [Nat.mul_assoc]
    change (3*(a+2*d)+1)/2=(3*a+1)/2+3*d
    omega

private theorem replay_sound (k a b A B p : Nat) (h : replay k (a,b) = some (A,B)) :
    run k (a+b*p) = A+B*p := by
  induction k generalizing A B with
  | zero =>
    change some (a,b) = some (A,B) at h
    cases h
    rfl
  | succ k ih =>
    cases hd : replay k (a,b) with
    | none => simp [replay,hd] at h
    | some ab =>
      obtain ⟨c,d⟩ := ab
      by_cases he : d%2=0
      · have result : affineStep c d = (A,B) := by simpa [replay,hd,he] using h
        change F (run k (a+b*p)) = A+B*p
        rw [ih c d hd,affineStep_sound c d p he,result]
      · simp [replay,hd,he] at h

theorem reachesCut (p : Nat) : run 78 (seed p) = cut p := by
  have replay78 : replay 78
      (142983671982090763069466665904252, 22481406345591620468079990587523072) =
      some (113210905883876335380222440378495, 17800216924396384720466289678832704) := by decide
  exact replay_sound 78 _ _ _ _ p replay78

private theorem appendRun (k n x : Nat) : run (k+n) x=run n (run k x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg F ih

theorem captureFromCorridor (p r u q w W h d : Nat) (rlo : 6≤r) (rhi : r≤10) (qlo : 13≤q)
    (hh : 0<h) (hf : W+1=2^h*d) (hod : d%2=1)
    (middle : run (7+r+2*q) (cut p)=W)
    (hd : cut p+1=2^r*u) (hj : 3^(r-1)*u=4*(4^q*w)+1)
    (hl : 32*W=3^(q+3)*w+7) :
    ∃ h M k, 0<h ∧ 0<M ∧ M<seed p ∧ M%27=20 ∧
      run k M=run ((85+r+2*q)+(h+2)) (seed p) ∧
      ((M=Even937.M1 W ∧ k=h+7) ∨ (M=Even937.M2 W ∧ k=h+3)) := by
  have clock : 85+r+2*q=78+(7+r+2*q) := by omega
  have atW : run (85+r+2*q) (seed p)=W := by
    rw [clock,appendRun,reachesCut,middle]
  exact Historical937Price.capture p r u q w W h d rlo rhi qlo hh hf hod atW hd hj hl

end Historical937Prefix
