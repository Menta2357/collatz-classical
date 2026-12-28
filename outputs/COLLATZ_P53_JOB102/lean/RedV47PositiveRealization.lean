import RedV47PositivePhysical
namespace RedV47
set_option maxHeartbeats 1500000
open AdaptiveOddRun
open RedV45 (coeff coeffOdd scaled)
theorem bit01 (d c : Nat) : bit d c<2 := by unfold bit;split <;> (try split) <;> decide
theorem liftStep (d c a b e f : Nat) (hb:b%2=1)
    (R:∀ t : Nat, e+f*t=3^d*(a+b*t)+c) :
    ∃ r A B C D : Nat, r<2 ∧ B%2=1 ∧ ∀ t : Nat,
      F (a+b*(r+2*t))=A+B*t ∧
      F (e+f*(r+2*t))=C+D*t ∧
      (if (next d c).1 then C+D*t+(next d c).2.2=3^(next d c).2.1*(A+B*t)
       else C+D*t=3^(next d c).2.1*(A+B*t)+(next d c).2.2) := by
  let r:=(a+bit d c)%2
  have hr:r<2 := Nat.mod_lt _ (by decide)
  let A:=F (a+b*r)
  let B:=coeff (a+b*r) b
  let C:=F (e+f*r)
  let D:=coeff (e+f*r) f
  refine ⟨r,A,B,C,D,hr,coeffOdd _ _ hb,?_⟩
  intro t
  have xp:(a+b*(r+2*t))%2=bit d c := by
    rw [Nat.add_mod,Nat.mul_mod,hb,Nat.one_mul]
    have H:=bit01 d c
    dsimp [r];omega
  have E1:F (a+b*(r+2*t))=A+B*t := by
    show F (a+b*(r+2*t))=F (a+b*r)+coeff (a+b*r) b*t
    rw [show a+b*(r+2*t)=a+b*r+2*(b*t) by rw [Nat.mul_add];ac_rfl]
    exact scaled _ _ _
  have E2:F (e+f*(r+2*t))=C+D*t := by
    show F (e+f*(r+2*t))=F (e+f*r)+coeff (e+f*r) f*t
    rw [show e+f*(r+2*t)=e+f*r+2*(f*t) by rw [Nat.mul_add];ac_rfl]
    exact scaled _ _ _
  have T:=physical d c _ _ (R (r+2*t)) xp
  rw [E1,E2] at T
  exact ⟨E1,E2,T⟩

theorem stitch (a b e f r A B C D n s : Nat) (hr:r<2) (hs:s<2^n)
    (H:∀ t : Nat, F (a+b*(r+2*t))=A+B*t ∧ F (e+f*(r+2*t))=C+D*t)
    (J:∀ t : Nat, orbit (A+B*(s+2^n*t)) n=orbit (C+D*(s+2^n*t)) n) :
    ∃ N R : Nat, R<2^N ∧ ∀ t : Nat,
      orbit (a+b*(R+2^N*t)) N=orbit (e+f*(R+2^N*t)) N := by
  refine ⟨n+1,r+2*s,?_,?_⟩
  · rw [Nat.pow_succ];omega
  · intro t
    have E:r+2*s+2^(n+1)*t=r+2*(s+2^n*t) := by rw [Nat.pow_succ,Nat.mul_add];ac_rfl
    rw [E]
    change orbit (F (a+b*(r+2*(s+2^n*t)))) n=orbit (F (e+f*(r+2*(s+2^n*t)))) n
    rw [(H _).1,(H _).2]
    exact J t

theorem meetRank (z : Nat) : ∀ d c a b e f : Nat,
    rank d c=z → b%2=1 → (∀ t : Nat, e+f*t=3^d*(a+b*t)+c) →
    ∃ n r : Nat, r<2^n ∧ ∀ t : Nat,
      orbit (a+b*(r+2^n*t)) n=orbit (e+f*(r+2^n*t)) n := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro d c a b e f P hb R
    by_cases done:d=0 ∧ c=0
    · obtain ⟨rfl,rfl⟩:=done
      refine ⟨0,0,by decide,?_⟩
      intro t
      simpa [orbit] using (R t).symm
    · obtain ⟨r,A,B,C,D,hr,hB,H⟩:=liftStep d c a b e f hb R
      have HP := progress d c (by omega)
      rcases HP with neg|pos
      · have RN : ∀ t : Nat, C+D*t+(next d c).2.2=3^(next d c).2.1*(A+B*t) := by
          intro t;have T:=(H t).2.2;simpa only [neg.1,if_true] using T
        obtain ⟨n,s,hs,J⟩:=RedV45.secondHeight 0 (next d c).2.1 (next d c).2.2 A B C D neg.2 hB RN
        exact stitch a b e f r A B C D (n+0+6) s hr hs (fun t=>⟨(H t).1,(H t).2.1⟩) (fun t=>by simpa only [matchOrbit] using J t)
      · have RP : ∀ t : Nat, C+D*t=3^(next d c).2.1*(A+B*t)+(next d c).2.2 := by
          intro t;have T:=(H t).2.2;simpa only [pos.1,if_false] using T
        have L:=pos.2
        rw [P] at L
        obtain ⟨n,s,hs,J⟩:=ih _ L (next d c).2.1 (next d c).2.2 A B C D rfl hB RP
        exact stitch a b e f r A B C D n s hr hs (fun t=>⟨(H t).1,(H t).2.1⟩) J

theorem positiveMeet (d c a b e f : Nat) (hb:b%2=1)
    (R:∀ t : Nat, e+f*t=3^d*(a+b*t)+c) :
    ∃ n r : Nat, r<2^n ∧ ∀ t : Nat,
      TerrasClock.orbit (a+b*(r+2^n*t)) n=TerrasClock.orbit (e+f*(r+2^n*t)) n := by
  obtain ⟨n,r,hr,H⟩:=meetRank (rank d c) d c a b e f rfl hb R
  exact ⟨n,r,hr,fun t=>by simpa only [matchOrbit] using H t⟩
#print axioms positiveMeet
end RedV47
