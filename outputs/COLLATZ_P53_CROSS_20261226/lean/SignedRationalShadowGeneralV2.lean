import FacundoSignedRationalGapZeroFamiliesV2
namespace SignedRationalShadowGeneralV2
open TerrasClock
set_option maxHeartbeats 600000
def step (x : Int) : Int := if x%2=1 then (3*x+1)/2 else x/2
def run (x : Int) : Nat → Int
 | 0 => x
 | k+1 => run (step x) k
def P (j : Nat) : Int := (3^j : Nat)
def D (k : Nat) : Int := (2^k : Nat)
theorem pSucc (j : Nat) : P (j+1)=3*P j := by simp [P,Nat.pow_succ,Int.natCast_mul,Int.mul_comm]
theorem dSucc (k : Nat) : D (k+1)=2*D k := by simp [D,Nat.pow_succ,Int.natCast_mul,Int.mul_comm]
theorem oddP (j : Nat) : P j%2=1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [pSucc,Int.mul_emod,ih]; decide
theorem divP (j : Nat) (J : 0<j) : P j%3=0 := by
  obtain ⟨l,rfl⟩ : ∃ l,j=l+1 := ⟨j-1,by omega⟩
  rw [pSucc,Int.mul_emod]; simp
theorem parity (j k : Nat) (x H a : Int)
    (E : P j*x=D (k+1)*H+a) : x%2=a%2 := by
  have E' := congrArg (fun z : Int => z%2) E
  change (P j*x)%2=(D (k+1)*H+a)%2 at E'
  rw [Int.mul_emod (P j) x,oddP,Int.one_mul,Int.emod_emod] at E'
  rw [dSucc,Int.add_emod,Int.mul_emod (2*D k) H,Int.mul_emod 2 (D k)] at E'
  simp at E'
  exact E'
theorem evenRel (j k : Nat) (x H a : Int) (A : a%2=0)
    (E : P j*x=D (k+1)*H+a) :
    P j*step x=D k*H+a/2 := by
  have X := parity j k x H a E
  have S : 2*step x=x := by unfold step; rw [if_neg (by omega : x%2≠1)]; omega
  have F : 2*(P j*step x)=2*(D k*H)+a := by
    calc
      _=P j*(2*step x) := by ac_rfl
      _=D (k+1)*H+a := by rw [S,E]
      _=_ := by rw [dSucc,Int.mul_assoc]
  omega
theorem oddRel (j k : Nat) (x H a : Int) (A : a%2=1)
    (E : P (j+1)*x=D (k+1)*H+a) :
    P j*step x=D k*H+(a+P j)/2 := by
  have X := parity (j+1) k x H a E
  have S : 2*step x=3*x+1 := by unfold step; rw [if_pos (by omega : x%2=1)]; omega
  have F : 2*(P j*step x)=2*(D k*H)+(a+P j) := by
    calc
      _=P j*(2*step x) := by ac_rfl
      _=P (j+1)*x+P j := by rw [S,pSucc,Int.mul_add,Int.mul_one]; ac_rfl
      _=_ := by rw [E,dSucc,Int.mul_assoc,Int.add_assoc]
  have O := oddP j
  omega
-- A signed valuation clock. The numerator may be negative; the condition is
-- only required while the remaining denominator contains a factor of three.
theorem cut (j : Nat) (a : Int) (A : j=0 ∨ a%3≠0) :
    ∃ k : Nat, ∃ b : Int, j≤k ∧ ∀ x H : Int,
      P j*x=D k*H+a → run x k=H+b := by
  induction j generalizing a with
  | zero =>
    refine ⟨0,a,by decide,?_⟩
    intro x H E
    simpa [P,D,run] using E
  | succ j ih =>
    have A3 : a%3≠0 := by rcases A with Q|Q <;> omega
    let motive := fun n : Nat => ∀ a : Int, a.natAbs=n → a%3≠0 →
      ∃ k : Nat, ∃ b : Int, j+1≤k ∧ ∀ x H : Int,
        P (j+1)*x=D k*H+a → run x k=H+b
    have aux (n : Nat) : motive n := by
      induction n using Nat.strongRecOn with
      | ind n rec =>
        intro a an nonzero
        by_cases even : a%2=0
        · have Da : 2∣a := ⟨a/2,by omega⟩
          have a0 : a≠0 := by omega
          have pos : 0<a.natAbs := Int.natAbs_pos.mpr a0
          have KL : (a/2).natAbs<n := by
            rw [Int.natAbs_ediv]
            simp [Da,←an]
            omega
          have A3' : (a/2)%3≠0 := by omega
          obtain ⟨k,b,K,F⟩ := rec _ KL (a/2) rfl A3'
          exact ⟨k+1,b,by omega,fun x H E=>F (step x) H (evenRel _ _ _ _ _ even E)⟩
        · have odd : a%2=1 := by omega
          have V : j=0 ∨ ((a+P j)/2)%3≠0 := by
            by_cases J : j=0
            · exact Or.inl J
            · right
              have P3 := divP j (by omega)
              have P2 := oddP j
              omega
          obtain ⟨k,b,K,F⟩ := ih ((a+P j)/2) V
          exact ⟨k+1,b,by omega,fun x H E=>F (step x) H (oddRel _ _ _ _ _ odd E)⟩
    exact aux _ a rfl A3
theorem stepNat (x : Nat) : step (x:Int)= (shortcut x:Int) := by
  unfold step shortcut
  have E : (x:Int)%2=(↑(x%2):Int) := by exact (Int.natCast_emod x 2).symm
  rw [E]
  by_cases X : x%2=1
  · simp [X,Int.natCast_ediv,Int.natCast_add,Int.natCast_mul]
  · have Z : x%2=0 := by omega
    simp [Z,Int.natCast_ediv]
theorem runNat (x k : Nat) : run (x:Int) k=(orbit x k:Int) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [run,stepNat,ih,show k+1=1+k by omega,orbit_add]
    rfl
theorem physical (j : Nat) (a : Int) (A : j=0 ∨ a%3≠0) :
    ∃ k : Nat, ∃ b : Int, j≤k ∧ ∀ x H : Nat,
      P j*(x:Int)=D k*(H:Int)+a → (orbit x k:Int)=(H:Int)+b := by
  obtain ⟨k,b,K,F⟩ := cut j a A
  refine ⟨k,b,K,?_⟩
  intro x H E
  rw [←runNat]
  exact F x H E
end SignedRationalShadowGeneralV2
