import ExponentDoubleBridge
namespace ExponentDoubleSkip
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
set_option maxHeartbeats 250000
set_option maxRecDepth 32768

private theorem residue (t k u : Nat) (e : 128*4^k*u=9*Q19Second.z.at t+7) : u%3=2 := by
  have q := ExponentPortfolioQ19.q19_congruence t k u e
  have qm := congrArg (fun n : Nat => n%3) q
  change ((u*4^k)%243)%3=206%3 at qm
  rw [show 243=81*3 by decide,Nat.mod_mul_left_mod,Nat.mul_mod,Nat.pow_mod,show 4%3=1 by decide,Nat.one_pow] at qm
  simpa only [show 1%3=1 by decide,Nat.mul_one,Nat.mod_mod,show 206%3=2 by decide] using qm

private theorem parameter (u : Nat) (dy : 2^99∣u) (ur : u%3=2) : ∃ v, u=U.at v := by
  obtain ⟨n,un⟩ := dy
  have nr : n%3=1 := by
    rw [un,Nat.mul_mod,show 2^99%3=2 by decide] at ur
    clear un
    omega
  have nd := Nat.mod_add_div n 3
  rw [nr] at nd
  refine ⟨n/3,?_⟩
  calc
    u=2^99*n := un
    _=2^99*(1+3*(n/3)) := congrArg (fun n : Nat => 2^99*n) nd.symm
    _=U.at (n/3) := by
      unfold U Prog.at
      rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm (2^99) 3]

private theorem budget (t k u : Nat) (hk : k≥8)
    (e : 128*4^k*u=9*Q19Second.z.at t+7) : 11000*4^8*u≤Q19Second.org t := by
  have b0 := ExponentPortfolioQ19.q19_price t 0 (4^k*u) (by simpa only [Nat.pow_zero,Nat.mul_one,Nat.mul_assoc] using e)
  have hh : 4^8≤4^k := Nat.pow_le_pow_right (by decide) hk
  have h := Nat.mul_le_mul_left 11000 (Nat.mul_le_mul_right u hh)
  rw [Nat.mul_assoc]
  exact Nat.le_trans h b0

theorem real_double (t k u : Nat) (hk : k≥8) (dy : 2^99∣u)
    (e : 128*4^k*u=9*Q19Second.z.at t+7) (get : Get (Q19Second.org t)) :
    Converges (3*u-1) → Converges (243*u-1) := by
  obtain ⟨v,hv⟩ := parameter u dy (residue t k u e)
  have bd := budget t k u hk e
  rw [hv] at bd ⊢
  exact bridge v (Q19Second.org t) bd get

#print axioms real_double
end ExponentDoubleSkip
