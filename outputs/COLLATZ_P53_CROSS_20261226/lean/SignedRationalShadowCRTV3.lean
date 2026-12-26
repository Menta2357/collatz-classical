import SignedRationalShadowCycle41V2
namespace SignedRationalShadowCRTV3
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicSignedOddRunUniformV2
open SignedRationalShadowCycle41V2
set_option maxHeartbeats 1000000
private theorem pow3odd (j : Nat) : 3^j%2=1 := by
  induction j with
  | zero=>decide
  | succ j ih=>rw [Nat.pow_succ,Nat.mul_mod,ih]
-- Every dyadic terminal class of H can be realized, with a whole cylinder.
theorem chooseD (h k q z : Nat) (Z : z<2^q) :
    ∃ d0 : Nat, d0<2^(k+1+q) ∧ d0%2=1 ∧
      (3^(m h)*d0)%2^(k+1+q)=1+2^(k+1)*z := by
  have P : 1<2^(k+1) := Nat.pow_lt_pow_right (by decide : 1<(2:Nat)) (show 0<k+1 by omega)
  have L : 1+2^(k+1)*z<2^(k+1+q) := by
    calc
      _<2^(k+1)+2^(k+1)*z := Nat.add_lt_add_right P _
      _=2^(k+1)*(z+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
      _≤2^(k+1)*2^q := Nat.mul_le_mul_left _ (by omega)
      _=2^(k+1+q) := (Nat.pow_add ..).symm
  obtain ⟨d0,dl,F⟩ := DyadicSelector.existsAffine 0 (3^(m h)) (1+2^(k+1)*z) (k+1+q) (pow3odd _)
  have F' : (3^(m h)*d0)%2^(k+1+q)=1+2^(k+1)*z := by simpa [Nat.mod_eq_of_lt L] using F
  have E : 2∣2^(k+1+q) := by
    rw [show k+1+q=k+q+1 by omega,Nat.pow_succ]
    exact ⟨2^(k+q),Nat.mul_comm _ _⟩
  have R := Nat.mod_mod_of_dvd (3^(m h)*d0) E
  rw [F',Nat.mul_mod, pow3odd,Nat.one_mul,Nat.mod_mod] at R
  rw [Nat.pow_succ',Nat.mul_assoc] at R
  exact ⟨d0,dl,by omega,F'⟩
theorem liftD (h k q z d0 v : Nat) (Z : z<2^q)
    (F : (3^(m h)*d0)%2^(k+1+q)=1+2^(k+1)*z) :
    ∃ H, 3^(m h)*(d0+2^(k+1+q)*v)=1+2^(k+1)*H ∧ H%2^q=z := by
  let d:=3^(m h)*d0/2^(k+1+q)
  let H:=z+2^q*(d+3^(m h)*v)
  have E := Nat.mod_add_div (3^(m h)*d0) (2^(k+1+q))
  rw [F] at E
  change 1+2^(k+1)*z+2^(k+1+q)*d=3^(m h)*d0 at E
  refine ⟨H,?_,?_⟩
  · rw [Nat.mul_add,←E]
    unfold H
    rw [show (2:Nat)^(k+1+q)=2^(k+1)*2^q by rw [Nat.pow_add]]
    simp only [Nat.mul_add,Nat.mul_assoc]
    ac_rfl
  · unfold H
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt Z]
def L (h n : Nat) := m h+(n-1)
def C (n : Nat) := 2^(n-1)+1
def K (h n k q : Nat) := L h n+(k+1+q)
def outer (h : Nat) := 2*m h
def period (row : Row) (h n k q : Nat) := row.sep+2*outer h+1+K h n k q
theorem chooseB (h n k q d0 : Nat) (_N : n=4 ∨ n=5)
    (DL : d0<2^(k+1+q)) (_DO : d0%2=1) :
    ∃ b0, b0<2^(K h n k q) ∧
      (3^(outer h)*b0)%2^(K h n k q)=2^(L h n)*d0-C n := by
  have X : 2^(L h n)*d0<2^(K h n k q) := by
    unfold K
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left DL (Nat.pow_pos (by decide))
  obtain ⟨b0,bl,E⟩ := DyadicSelector.existsAffine 0 (3^(outer h)) (2^(L h n)*d0-C n) (K h n k q) (pow3odd _)
  have E' : (3^(outer h)*b0)%2^(K h n k q)=2^(L h n)*d0-C n := by
    rw [Nat.zero_add] at E
    exact E.trans (Nat.mod_eq_of_lt (by omega))
  exact ⟨b0,bl,E'⟩
theorem normalize (h n k q d0 b : Nat) (N : n=4 ∨ n=5) (DO : d0%2=1)
    (B : (3^(outer h)*b)%2^(K h n k q)=2^(L h n)*d0-C n) :
    ∃ v, let d:=d0+2^(k+1+q)*v
      0<d ∧ b%2=1 ∧ 3^(outer h)*b+1=2^(n-1)*c (m h) d := by
  have S : C n≤2^(L h n)*d0 := by
    have Q : 2^(n-1+1)≤2^(L h n) := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by unfold L m; omega)
    have R := Nat.mul_le_mul_right d0 Q
    rcases N with rfl|rfl
    · change 16*d0≤2^(L h 4)*d0 at R
      change 9≤2^(L h 4)*d0
      omega
    · change 32*d0≤2^(L h 5)*d0 at R
      change 17≤2^(L h 5)*d0
      omega
  let v:=3^(outer h)*b/2^(K h n k q)
  let d:=d0+2^(k+1+q)*v
  have E := Nat.mod_add_div (3^(outer h)*b) (2^(K h n k q))
  rw [B] at E
  change 2^(L h n)*d0-C n+2^(K h n k q)*v=3^(outer h)*b at E
  unfold K at E
  rw [Nat.pow_add] at E
  have Q : 2^(L h n)*d=3^(outer h)*b+C n := by
    unfold d
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega
  have Q' : 2^(n-1)*(2^(m h)*d)=3^(outer h)*b+C n := by
    rw [←Nat.mul_assoc,←Nat.pow_add,show n-1+m h=L h n by unfold L; omega]
    exact Q
  have P : 0<d := by unfold d; omega
  have U : 3^(outer h)*b+1=2^(n-1)*c (m h) d := by
    unfold c
    have V : 0<2^(m h)*d:=Nat.mul_pos (Nat.pow_pos (by decide)) P
    rcases N with rfl|rfl
    · change 8*(2^(m h)*d)=3^(outer h)*b+9 at Q'
      change 3^(outer h)*b+1=8*(2^(m h)*d-1)
      omega
    · change 16*(2^(m h)*d)=3^(outer h)*b+17 at Q'
      change 3^(outer h)*b+1=16*(2^(m h)*d-1)
      omega
  have bp : b%2=1 := by
    have l : 0<L h n := by unfold L m; omega
    have F : 2∣2^(L h n) := by
      obtain ⟨l',el⟩ : ∃ l',L h n=l'+1 := ⟨L h n-1,by omega⟩
      rw [el,Nat.pow_succ]
      exact ⟨2^l',Nat.mul_comm _ _⟩
    have J := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans F (Nat.dvd_mul_right _ d))
    rw [Q,Nat.add_mod,Nat.mul_mod,pow3odd,Nat.one_mul,Nat.mod_mod] at J
    rcases N with rfl|rfl <;> change (b%2+1)%2=0 at J <;> omega
  exact ⟨v,P,bp,U⟩
theorem uniformCRT (row : Row) (rm : row∈entries) (h n k q z : Nat)
    (N : n=4 ∨ n=5) (Z : z<2^q) :
    ∃ t0, t0<2^(period row h n k q) ∧ ∀ w : Nat, ∃ d b H : Nat,
      0<d ∧ b%2=1 ∧
      row.e.base.at (t0+2^(period row h n k q)*w)+1=2^row.sep*(1+2*(4^(outer h)*b)) ∧
      3^(outer h)*b+1=2^(n-1)*c (m h) d ∧
      3^(m h)*d=1+2^(k+1)*H ∧ H%2^q=z := by
  obtain ⟨d0,dl,DO,F⟩ := chooseD h k q z Z
  obtain ⟨b0,bl,E⟩ := chooseB h n k q d0 N dl DO
  obtain ⟨t0,lt,J⟩ := ShadowBurdaDyadicSignedBridge19Lift.lift row rm (outer h) (K h n k q) b0 bl
  refine ⟨t0,lt,?_⟩
  intro w
  obtain ⟨b,G,B⟩ := J w
  have M : (3^(outer h)*b)%2^(K h n k q)=2^(L h n)*d0-C n := by
    rw [Nat.mul_mod (3^(outer h)) b,B]
    rw [Nat.mul_mod (3^(outer h)) b0,Nat.mod_eq_of_lt bl] at E
    exact E
  obtain ⟨v,D,BP,U⟩ := normalize h n k q d0 b N DO M
  obtain ⟨H,H1,H2⟩ := liftD h k q z d0 v Z F
  exact ⟨_,b,H,D,BP,G,U,H1,H2⟩
end SignedRationalShadowCRTV3
