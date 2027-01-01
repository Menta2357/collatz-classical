import Mer513
import Mer514

namespace Mer515
open Mer273 (q q0)
open Mer512 (Accept)
open Mer513 (GuardLang)

set_option maxHeartbeats 1500000

theorem length {r l : Nat} (a : Accept r l) : 2≤l := by
  cases a <;> omega

-- Reduce the target, not the witness: r need not be the least representative.
theorem solve (base p target k : Nat) :
    ∃ u < 2^k, ∀ x : Nat, x ≡ u [MOD 2^k] →
      base+3^p*x ≡ target [MOD 2^k] := by
  have odd : 3^p%2=1 := by
    rw [Nat.pow_mod,show 3%2=1 by decide,one_pow]
    decide
  have h := Mer399OE.solveSpec base (3^p) (target%2^k) k
    (Nat.mod_lt _ (Nat.pow_pos (by decide : 0<2))) odd
    (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _)
  refine ⟨_,h.1,?_⟩
  intro x e
  exact (h.2 x).mpr (Eq.trans e (Nat.mod_eq_of_lt h.1))

theorem power (p target k : Nat) :
    ∃ u < 2^k, ∀ x : Nat, x ≡ u [MOD 2^k] → 3^p*x ≡ target [MOD 2^k] := by
  simpa only [Nat.zero_add] using solve 0 p target k

theorem progression {r l d g : Nat} (a : Accept r l) (phase : r%4=2)
    (hd : 5≤d) (_hg : 1≤g) :
    ∃ T < 2^(2*d+1+2*g+l), ∀ j : Nat,
      GuardLang d g (T+2^(2*d+1+2*g+l)*j) l := by
  rw [show 2*d+1+2*g+l=2*d+(2*g+1+l) by omega]
  obtain ⟨b,_,hb⟩ := power g r l
  obtain ⟨z,_,hz⟩ := power d (1+2^(2*g+1)*b) (2*g+1+l)
  obtain ⟨T,lt,ht⟩ := solve q0 292 (1+2^(2*d)*z) (2*d+(2*g+1+l))
  refine ⟨T,lt,?_⟩
  intro j
  have eq := ht (T+2^(2*d+(2*g+1+l))*j) (Nat.add_mul_mod_self_left _ _ _)
  obtain ⟨u,eu,mu⟩ := Mer514.split (k:=2*d) (l:=2*g+1+l)
    (Nat.one_lt_pow (by omega : 2*d≠0) (by decide : 1<(2:Nat))) eq
  have pos : 2*g+1≠0 := by omega
  obtain ⟨v,ev,mv⟩ := Mer514.split (k:=2*g+1) (l:=l)
    (Nat.one_lt_pow pos (by decide : 1<(2:Nat))) (hz u mu)
  have f := hb v mv
  have four : 4 ∣ 2^l := Nat.pow_dvd_pow 2 (length a)
  exact ⟨u,v,eu,ev,Eq.trans (f.of_dvd four) phase,Mer514.cylinder a _ f⟩

end Mer515
