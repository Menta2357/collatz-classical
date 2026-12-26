import ShadowChange
namespace ShadowSignature
open TerrasClock (orbit)
open CentralBridge CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 600000

def odds (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => x%2 + odds (orbit x 1) n

def sig (x n : Nat) : Int := 2*(odds x n : Int)-(n:Int)

private theorem stepLine (x t : Nat) :
    orbit (x+2*t) 1 = orbit x 1 + 3^(x%2)*t := by
  simp only [TerrasClock.orbit,TerrasClock.shortcut]
  by_cases h : x%2=1
  · rw [if_pos (by omega),if_pos h,h,Nat.pow_one]
    omega
  · rw [if_neg (by omega),if_neg h,show x%2=0 by omega,Nat.pow_zero]
    omega

theorem affine (x n t : Nat) :
    orbit (x+2^n*t) n = orbit x n + 3^(odds x n)*t := by
  induction n generalizing x t with
  | zero => simp [odds,TerrasClock.orbit]
  | succ n ih =>
    rw [odds,Nat.pow_add 3, Nat.pow_succ',Nat.mul_assoc 2,
      Nat.add_comm n 1,TerrasClock.orbit_add,TerrasClock.orbit_add x,stepLine,
      show 3^(x%2)*(2^n*t)=2^n*(3^(x%2)*t) by ac_rfl,ih]
    congr 1
    ac_rfl

theorem padding {x n : Nat} (h : orbit x n=1) (a t : Nat) :
    orbit (x+2^(n+2*a)*t) (n+2*a)=1+3^(odds x n+a)*t := by
  induction a generalizing t with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,h] using affine x n t
  | succ a ih =>
    rw [Nat.mul_succ,Nat.add_assoc n (2*a) 2 |>.symm,Nat.pow_add 2 (n+2*a) 2,
        Nat.mul_assoc (2^(n+2*a)),TerrasClock.orbit_add,ih,
        show 3^(odds x n+a)*(2^2*t)=2^2*(3^(odds x n+a)*t) by ac_rfl,
        affine,show orbit 1 2=1 by decide +kernel,show odds 1 2=1 by decide +kernel,
        Nat.add_assoc (odds x n) a 1 |>.symm, Nat.pow_succ 3 (odds x n+a),Nat.pow_one]
    congr 1
    ac_rfl

def Fits (x z l r c D : Nat) :=
  orbit x l=1 ∧ orbit z r=1 ∧ sig z r=sig x l-2*(c:Int)-(D:Int)

theorem align {x z l r c D : Nat} (h : Fits x z l r c D) :
    ∃ L, ∀ t : Nat,
      orbit (x+2^L*t) L=orbit (z+2^D*(3^c*(2^L*t))) (L+D) := by
  obtain ⟨hl,hr,e⟩ := h
  unfold sig at e
  let a := odds z r+c-odds x l
  let b := odds x l-(odds z r+c)
  have clocks : l+2*a+D=r+2*b := by unfold a b; omega
  have counts : odds x l+a=odds z r+b+c := by unfold a b; omega
  refine ⟨l+2*a,?_⟩
  intro t
  rw [padding hl,show 2^D*(3^c*(2^(l+2*a)*t))=2^(l+2*a+D)*(3^c*t) by
        rw [Nat.pow_add 2 (l+2*a) D]; ac_rfl,clocks,padding hr,counts,
      Nat.pow_add 3 (odds z r+b) c,Nat.mul_assoc]

theorem extend {x z c D L : Nat}
    (h : ∀ t : Nat, orbit (x+2^L*t) L=orbit (z+2^D*(3^c*(2^L*t))) (L+D))
    {k : Nat} (hk : L≤k) (t : Nat) :
    Converges (x+2^k*t) ↔ Converges (z+2^D*(3^c*(2^k*t))) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.pow_add 2 L v,Nat.mul_assoc (2^L)]
  exact (converges_shift _ L).symm.trans
    ((iff_of_eq (congrArg Converges (h (2^v*t)))).trans (converges_shift _ (L+D)))

end ShadowSignature
