import ShadowBurdaDyadicGapGrowNormalize
namespace ShadowBurdaDyadicGapMixedGrowthV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 5000000
def M : Nat := 16384
def L : Nat := 19683
def start (v : Nat) : Nat := M*v+14838
def finish (v : Nat) : Nat := L*v+17830
theorem step (v : Nat) :
    orbit (start v) 14=finish v ∧ orbit (start v+3) 14=finish v+3 := by
  have A := meet_sound ⟨14838,16384⟩ 14 ⟨17830,19683⟩ 0 (by decide +kernel) v
  have B := meet_sound ⟨14841,16384⟩ 14 ⟨17833,19683⟩ 0 (by decide +kernel) v
  change orbit (14838+16384*v) 14=17830+19683*v at A
  change orbit (14841+16384*v) 14=17833+19683*v at B
  unfold start finish M L
  rw [show 16384*v+14838=14838+16384*v by omega,
      show 14838+16384*v+3=14841+16384*v by omega,
      show 19683*v+17830=17830+19683*v by omega,
      show 17830+19683*v+3=17833+19683*v by omega]
  exact ⟨A,B⟩
theorem grows (v : Nat) : start v<finish v := by
  unfold start finish M L
  omega
theorem startClass (v : Nat) : start v%M=14838 := by unfold start M; omega
private theorem Lodd (n : Nat) : (L^n)%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]; decide
def Run (n a b : Nat) : Prop :=
  ∀ t, let p:=a+M^n*t
    orbit p (14*n)=b+L^n*t ∧
    orbit (p+3) (14*n)=b+L^n*t+3 ∧
    ∀ j, j<n → orbit p (14*j)%M=14838 ∧
      orbit (p+3) (14*j)=orbit p (14*j)+3 ∧
      orbit p (14*j)<orbit p (14*(j+1))
theorem arbitrary (n : Nat) : ∃ a b, Run n a b := by
  induction n with
  | zero =>
    refine ⟨0,0,?_⟩
    intro t
    simp [Run,orbit]
  | succ n ih =>
    obtain ⟨a,b,H⟩ := ih
    obtain ⟨t0,tl,C⟩ := DyadicSelector.existsAffine b (L^n) 14838 14 (Lodd n)
    let B:=b+L^n*t0
    have Bmod : B%M=14838 := by simpa [B,M] using C
    have E0 := Nat.mod_add_div B M
    rw [Bmod] at E0
    let a' := a+M^n*t0
    let b' := L*(B/M)+17830
    refine ⟨a',b',?_⟩
    intro v
    dsimp only
    let t:=t0+M*v
    let p:=a+M^n*t
    let w:=B/M+L^n*v
    have New : a'+M^(n+1)*v=p := by
      dsimp [a',p,t]; rw [Nat.pow_succ]; simp only [Nat.mul_add,Nat.mul_assoc]; ac_rfl
    have End : b+L^n*t=start w := by
      calc
        b+L^n*t = B+M*(L^n*v) := by dsimp [B,t]; rw [Nat.mul_add]; ac_rfl
        _ = (14838+M*(B/M))+M*(L^n*v) := by rw [E0]
        _ = start w := by simp [start,w,Nat.mul_add]; ac_rfl
    have End' : b'+L^(n+1)*v=finish w := by
      dsimp [b',finish,w]; rw [Nat.pow_succ]; simp only [Nat.mul_add,Nat.mul_assoc]; ac_rfl
    obtain ⟨X,Y,Z⟩ := H t
    change orbit p (14*n)=b+L^n*t at X
    change orbit (p+3) (14*n)=b+L^n*t+3 at Y
    have S := step w
    have K : 14*(n+1)=14*n+14 := by omega
    rw [New,End']
    refine ⟨?_,?_,?_⟩
    · rw [K,orbit_add,X,End,S.1]
    · rw [K,orbit_add,Y,End,S.2]
    · intro j hj
      by_cases J : j<n
      · exact Z j J
      · have Jn : j=n := by omega
        subst j
        rw [X,Y,End,K,orbit_add,X,End,S.1]
        exact ⟨startClass w,rfl,grows w⟩
end ShadowBurdaDyadicGapMixedGrowthV2
