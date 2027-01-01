import R370Y58HeightBase
import Job103Phase1021Gap15Delta

namespace R370Y58Height
open Phase85Unweighted

/-- An affine root cannot meet an affine source if their residues differ modulo
a divisor of both strides. -/
theorem affineDisjoint (p q : Prog) (m : Nat)
    (hp : p.d % m = 0) (hq : q.d % m = 0) (hn : p.a % m ≠ q.a % m)
    (t u : Nat) : p.at t ≠ q.at u := by
  intro eq
  apply hn
  have res := congrArg (fun x : Nat => x % m) eq
  simpa only [Prog.at,Nat.add_mod,Nat.mul_mod,hp,hq,Nat.zero_mul,
    Nat.zero_mod,Nat.add_zero,Nat.mod_mod] using res

theorem originOutside101 (t : Nat) : ¬Job101Phase1021Shadow39Delta.Support (a.at t) := by
  rintro ⟨u,eq⟩
  exact affineDisjoint a ⟨1125899906841597,1125899906842624⟩
    1125899906842624 (by decide +kernel) (by decide +kernel) (by decide +kernel) t u eq

theorem originOutside102 (t : Nat) : ¬Job102Phase1021SignedGap6Delta.Support (a.at t) := by
  rintro ⟨u,eq⟩
  exact affineDisjoint a NexoPhase1021SignedGap6Direct.O
    17179869184 (by decide +kernel) (by decide +kernel) (by decide +kernel) t u eq

theorem originOutside103 (t : Nat) : ¬Job103Phase1021Gap15Delta.Support (a.at t) := by
  rintro ⟨u,_,_,_,eq,_,_⟩
  exact affineDisjoint a NexoPhase1021Gap15Direct.O
    262144 (by decide +kernel) (by decide +kernel) (by decide +kernel) t u eq

theorem originOutsideUpdated (t : Nat)
    (older : ¬Job100Phase1021Gap6Delta.Updated (a.at t)) :
    ¬Job103Phase1021Gap15Delta.Updated (a.at t) := by
  rintro (((old|one)|two)|three)
  · exact older old
  · exact originOutside101 t one.1
  · exact originOutside102 t two.1
  · exact originOutside103 t three.1

end R370Y58Height
