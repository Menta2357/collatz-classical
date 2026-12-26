import Offset2Expanded

namespace K16Iff
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

private theorem mulOdd {x y : Nat} (hx : x%2=1) (hy : y%2=1) : x*y%2=1 := by
  rw [Nat.mul_mod,hx,hy]
private theorem odd3 (n : Nat) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; exact mulOdd ih (by decide)

private theorem beforeOdd {p : Nat} (hp : ForwardQ64.Before37 p) : p%2=1 := by
  rcases hp with ⟨n,d,rfl,ok⟩|⟨q,rfl,_⟩
  · have he : (3^n*d)%2=0 := by
      rw [← Nat.mod_mod_of_dvd _ (show 2∣64 by decide)]
      unfold ReverseQ64.Terminal at ok
      rcases ok with h|h|h|h|h|h|h <;> rw [h] <;> decide
    rw [Nat.mul_mod,odd3,Nat.one_mul,Nat.mod_mod] at he
    have hh : (4^n*d)%2=0 := by rw [Nat.mul_mod,he,Nat.mul_zero]
    omega
  · omega

theorem noLift {x : Nat} (hx : x%4=0) : ¬Lift37Q64.Guard x := by
  rintro ⟨h,m,e,hg⟩
  cases h with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at e hg
    rcases hg with hb|⟨k,ek,_⟩
    · have := beforeOdd hb
      omega
    · omega
  | succ h =>
    rw [Nat.pow_succ, Nat.mul_comm (4^h) 4,Nat.mul_assoc] at e
    omega

private theorem liftOfBefore {p : Nat} (hp : ForwardQ64.Before37 p) :
    Lift37Q64.Guard p := by
  have he := beforeOdd hp
  refine ⟨0,p-1,by simp only [Nat.pow_zero,Nat.one_mul]; omega,Or.inl ?_⟩
  rwa [show 1+3^0*(p-1)=p by simp only [Nat.pow_zero,Nat.one_mul]; omega]

private theorem expandedOfEven {p : Nat} (h : EvenOffsetMacro.Guard p) :
    Offset2Expanded.Guard p := by
  obtain ⟨i,m,q,e,f,g⟩ := h
  exact ⟨i,m,e,Or.inl ⟨q,f,liftOfBefore g⟩⟩

-- Either the witness consumes the first factor of four, or the odd
-- terminal reduces to EvenOffsetMacro at exactly the same smaller input.
private theorem peel (d : Nat) (hg : Offset2Expanded.Guard (1+4*d)) :
    Offset2Expanded.Guard (1+3*d) := by
  obtain ⟨i,m,e,r⟩ := hg
  cases i with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at e r
    rcases r with ⟨q,f,_⟩|⟨q,f,off⟩
    · omega
    · rcases off with ⟨v,g,ev⟩|⟨v,g,_⟩
      · rw [show 1+3*d=v by omega]
        exact expandedOfEven ev
      · omega
  | succ i =>
    rw [Nat.pow_succ,Nat.mul_comm (4^i) 4,Nat.mul_assoc] at e
    rw [Nat.pow_succ,Nat.mul_comm (3^i) 3,Nat.mul_assoc] at r
    have ed : d=4^i*m := by omega
    refine ⟨i,3*m,?_,?_⟩
    · rw [ed,show 4^i*(3*m)=3*(4^i*m) by ac_rfl]
    · rw [show 3^i*(3*m)=3*(3^i*m) by ac_rfl]
      exact r

theorem expanded_iff (a B : Nat) (odd : B%2=1) :
    Offset2Expanded.Guard (1+4^a*B) ↔ Lift37Q64.Guard ((1+3^a*B)/2) := by
  constructor
  · induction a generalizing B with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul]
      rintro ⟨i,m,e,r⟩
      cases i with
      | zero =>
        simp only [Nat.pow_zero,Nat.one_mul] at e r
        rcases r with ⟨q,f,g⟩|⟨q,f,_⟩
        · rwa [show (1+B)/2=q by omega]
        · omega
      | succ i =>
        rw [Nat.pow_succ,Nat.mul_comm (4^i) 4,Nat.mul_assoc] at e
        omega
    | succ a ih =>
      intro hg
      rw [Nat.pow_succ,Nat.mul_comm (4^a) 4,Nat.mul_assoc] at hg
      have hh := peel _ hg
      rw [show 3*(4^a*B)=4^a*(3*B) by ac_rfl] at hh
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact ih (3*B) (mulOdd (by decide) odd) hh
  · intro g
    have ho := mulOdd (odd3 a) odd
    exact ⟨a,B,rfl,Or.inl ⟨(1+3^a*B)/2,by omega,g⟩⟩

theorem joint_veto (a B : Nat) (odd : B%2=1)
    (bad : (3^a*B)%8=5 ∨ (3^a*B)%8=7) :
    ¬(Offset2Expanded.Guard (1+4^a*B) ∧
      Offset2Expanded.Guard (3*(1+4^a*B)-2)) := by
  rintro ⟨l,r⟩
  have e : 3*(1+4^a*B)-2=1+4^a*(3*B) := by
    rw [show 4^a*(3*B)=3*(4^a*B) by ac_rfl]
    omega
  rw [e,expanded_iff a (3*B) (mulOdd (by decide) odd),
    show 3^a*(3*B)=3*(3^a*B) by ac_rfl] at r
  rw [expanded_iff a B odd] at l
  rcases bad with h|h
  · exact noLift (x:=(1+3*(3^a*B))/2) (by omega) r
  · exact noLift (x:=(1+3^a*B)/2) (by omega) l

end K16Iff
