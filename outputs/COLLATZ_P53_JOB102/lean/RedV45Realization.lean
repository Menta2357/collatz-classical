import RedV45Physical
namespace RedV45
open AdaptiveOddRun (F orbit)
set_option maxHeartbeats 1500000
def coeff (a b : Nat) := if a%2=1 then 3*b else b
theorem coeffOdd (a b : Nat) (hb:b%2=1) : coeff a b%2=1 := by
  unfold coeff
  split
  · omega
  · exact hb
theorem scaled (a b t : Nat) : F (a+2*(b*t))=F a+coeff a b*t := by
  have E : (a+2*(b*t))%2=a%2 := by omega
  unfold F coeff
  rw [E]
  split
  · rw [Nat.mul_assoc]
    omega
  · omega
theorem liftStep (d c a b e f : Nat) (hc:0<c) (hb:b%2=1)
    (R:∀ t : Nat, e+f*t+c=3^d*(a+b*t)) :
    ∃ r A B C D : Nat, r<2 ∧ B%2=1 ∧
      ∀ t : Nat, F (a+b*(r+2*t))=A+B*t ∧ F (e+f*(r+2*t))=C+D*t ∧
        C+D*t+(step d c).2=3^(step d c).1*(A+B*t) := by
  let r := (a+bit d c)%2
  let A := F (a+b*r)
  let B := coeff (a+b*r) b
  let C := F (e+f*r)
  let D := coeff (e+f*r) f
  have hr : r<2 := Nat.mod_lt _ (by decide)
  refine ⟨r,A,B,C,D,hr,coeffOdd _ _ hb,?_⟩
  intro t
  have xp : (a+b*(r+2*t))%2=bit d c := by
    have H : (r+2*t)%2=r := by omega
    rw [Nat.add_mod,Nat.mul_mod,hb,H,Nat.one_mul]
    have Q := bit01 d c
    dsimp [r]
    omega
  have E1 : F (a+b*(r+2*t))=A+B*t := by
    show F (a+b*(r+2*t))=F (a+b*r)+coeff (a+b*r) b*t
    rw [show a+b*(r+2*t)=(a+b*r)+2*(b*t) by rw [Nat.mul_add];ac_rfl]
    exact scaled _ _ _
  have E2 : F (e+f*(r+2*t))=C+D*t := by
    show F (e+f*(r+2*t))=F (e+f*r)+coeff (e+f*r) f*t
    rw [show e+f*(r+2*t)=(e+f*r)+2*(f*t) by rw [Nat.mul_add];ac_rfl]
    exact scaled _ _ _
  have T := physical d c _ _ hc (R (r+2*t)) xp
  rw [E1,E2] at T
  exact ⟨E1,E2,T⟩
theorem realize (n d c a b e f : Nat) (hc:0<c) (hb:b%2=1)
    (R:∀ t : Nat, e+f*t+c=3^d*(a+b*t)) :
    ∃ r A B C D : Nat, r<2^n ∧ B%2=1 ∧
      ∀ t : Nat, orbit (a+b*(r+2^n*t)) n=A+B*t ∧
        orbit (e+f*(r+2^n*t)) n=C+D*t ∧
        C+D*t+(run (d,c) n).2=3^(run (d,c) n).1*(A+B*t) := by
  induction n generalizing d c a b e f with
  | zero =>
    refine ⟨0,a,b,e,f,by decide,hb,?_⟩
    intro t
    simpa [orbit,run] using R t
  | succ n ih =>
    obtain ⟨r,A,B,C,D,hr,hB,H⟩:=liftStep d c a b e f hc hb R
    obtain ⟨r2,A2,B2,C2,D2,hr2,hB2,Q⟩:=ih (step d c).1 (step d c).2 A B C D (step_pos d c hc) hB (fun t=>(H t).2.2)
    refine ⟨r+2*r2,A2,B2,C2,D2,?_,hB2,?_⟩
    · rw [Nat.pow_succ];omega
    · intro t
      have E : r+2*r2+2^(n+1)*t=r+2*(r2+2^n*t) := by
        rw [Nat.pow_succ,Nat.mul_add]
        ac_rfl
      rw [E]
      change orbit (F (a+b*(r+2*(r2+2^n*t)))) n=A2+B2*t ∧
        orbit (F (e+f*(r+2*(r2+2^n*t)))) n=C2+D2*t ∧ _
      rw [(H _).1,(H _).2.1]
      exact Q t
theorem reachProgression (d c a b e f : Nat) (hc:0<c) (hb:b%2=1)
    (R:∀ t : Nat, e+f*t+c=3^d*(a+b*t)) :
    ∃ n r A B : Nat, r<2^n ∧ B%2=1 ∧
      ∀ t : Nat, orbit (a+b*(r+2^n*t)) n=A+B*t ∧
        orbit (e+f*(r+2^n*t)) n+2=3*(A+B*t) := by
  obtain ⟨n,N⟩:=termination d c hc
  obtain ⟨r,A,B,C,D,hr,hB,H⟩:=realize n d c a b e f hc hb R
  refine ⟨n,r,A,B,hr,hB,?_⟩
  intro t
  have T:=H t
  rw [N] at T
  exact ⟨T.1,by rw [T.2.1];exact T.2.2⟩
#print axioms reachProgression
end RedV45
